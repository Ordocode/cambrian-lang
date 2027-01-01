// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! Conservative, route-local deployment identity flow. Equality means equal
//! values on a co-executable path, not equal source text. Unknown computations
//! are fresh values; a lexical capture preserves its value across state changes.

use std::collections::HashMap;

use crate::ast::{
    BinOp, Entity, Expr, ExprKind, Pattern, Program, Route, RouteAction, RouteBody, Type, UnaryOp,
};
use cambrian_core::U256;

#[derive(Debug, Clone, PartialEq)]
enum Value {
    Integer(U256),
    Boolean(bool),
    Text(String),
    Symbol { id: usize, ty: Option<Type> },
    Cast(Box<Value>, Type),
    Binary(Box<Value>, BinOp, Box<Value>),
    Tuple(Vec<Value>),
}

#[derive(Clone)]
struct Environment {
    locals: HashMap<String, Value>,
    members: HashMap<String, Value>,
    live: bool,
    path: Vec<(usize, bool)>,
}

#[derive(Clone)]
struct Deployment {
    target: String,
    identity: Option<Vec<(Type, Value)>>,
    path: Vec<(usize, bool)>,
    in_loop: bool,
}

/// At most one diagnostic per target, in authored first-seen order.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DeploymentCollision {
    pub target: String,
    pub proven: bool,
}

struct Flow<'a> {
    program: &'a Program,
    entity: &'a Entity,
    next_id: usize,
    deployments: Vec<Deployment>,
    conditions: Vec<(Value, usize)>,
}

impl Flow<'_> {
    fn fresh(&mut self, ty: Option<Type>) -> Value {
        let id = self.next_id;
        self.next_id += 1;
        Value::Symbol { id, ty }
    }

    fn value(&mut self, expr: &Expr, env: &Environment) -> Value {
        match &expr.kind {
            ExprKind::IntLiteral(n) => Value::Integer(*n),
            ExprKind::BoolLiteral(b) => Value::Boolean(*b),
            ExprKind::StringLiteral(s) => Value::Text(s.clone()),
            ExprKind::Ident(name) => env
                .locals
                .get(name)
                .or_else(|| env.members.get(name))
                .cloned()
                .unwrap_or_else(|| self.fresh(None)),
            ExprKind::Cast(inner, ty) => Value::Cast(Box::new(self.value(inner, env)), ty.clone()),
            ExprKind::Tuple(items) => Value::Tuple(items.iter().map(|e| self.value(e, env)).collect()),
            ExprKind::BinOp(lhs, op, rhs) => {
                let a = self.value(lhs, env);
                let b = self.value(rhs, env);
                if let (Value::Integer(x), Value::Integer(y)) = (&a, &b) {
                    let result = match op {
                        BinOp::Add if *x <= U256::MAX.wrapping_sub(*y) => Some(x.wrapping_add(*y)),
                        BinOp::Sub if x >= y => Some(x.wrapping_sub(*y)),
                        // Do not fold narrowing casts or width-dependent wrapping arithmetic.
                        _ => None,
                    };
                    if let Some(n) = result {
                        return Value::Integer(n);
                    }
                }
                Value::Binary(Box::new(a), op.clone(), Box::new(b))
            }
            // Even identical calls may observe different state/environment.
            // Once captured, the resulting symbol is immutable in its scope.
            _ => self.fresh(None),
        }
    }

    fn bind(&mut self, pattern: &Pattern, value: Value, env: &mut Environment) {
        match pattern {
            Pattern::Ident(name) => {
                env.locals.insert(name.clone(), value);
            }
            Pattern::Tuple(patterns) => {
                if let Value::Tuple(values) = value {
                    for (pat, val) in patterns.iter().zip(values) {
                        self.bind(pat, val, env);
                    }
                } else {
                    for pat in patterns {
                        let val = self.fresh(None);
                        self.bind(pat, val, env);
                    }
                }
            }
            Pattern::Some(inner) | Pattern::Deref(inner) => {
                let val = self.fresh(None);
                self.bind(inner, val, env);
            }
            _ => {}
        }
    }

    fn invalidate_members(&mut self, env: &mut Environment) {
        for member in &self.entity.members {
            if !member.is_identity {
                env.members
                    .insert(member.name.clone(), self.fresh(Some(member.ty.clone())));
            }
        }
    }

    fn transforms(&mut self, route: &Route, phase: Option<&str>, env: &mut Environment) {
        // State revision changes even if the transform expression is textually
        // unchanged. We do not claim injectivity of arithmetic or map updates.
        for member in &self.entity.members {
            if member
                .transforms
                .iter()
                .any(|t| t.route_name == route.name && t.phase.as_deref() == phase)
            {
                env.members
                    .insert(member.name.clone(), self.fresh(Some(member.ty.clone())));
            }
        }
    }

    fn actions(
        &mut self,
        actions: &[RouteAction],
        env: &mut Environment,
        path: &[(usize, bool)],
        in_loop: bool,
    ) {
        env.path = path.to_vec();
        for action in actions {
            if !env.live {
                break;
            }
            match action {
                RouteAction::Let { pattern, value } => {
                    let value = self.value(value, env);
                    self.bind(pattern, value, env);
                }
                RouteAction::Deploy {
                    entity,
                    constructor_args,
                    ..
                } => {
                    let program = self.program;
                    let target = program.entities.iter().find(|e| e.name == *entity);
                    let identity = target.and_then(|target| {
                        let members: Vec<_> =
                            target.members.iter().filter(|m| m.is_identity).collect();
                        if constructor_args.len() < members.len() {
                            return None;
                        }
                        Some(
                            members
                                .iter()
                                .zip(constructor_args)
                                .map(|(member, arg)| (member.ty.clone(), self.value(arg, env)))
                                .collect(),
                        )
                    });
                    self.deployments.push(Deployment {
                        target: entity.clone(),
                        identity,
                        path: env.path.clone(),
                        in_loop,
                    });
                    // An initializer may synchronously call back into this entity.
                    let callback = target
                        .map(|target| {
                            target
                                .routes
                                .iter()
                                .filter(|r| crate::ast::is_init_route(r))
                                .any(|r| {
                                    let mut callback = false;
                                    crate::analysis::walk::for_each_route_action(&r.body, |a| {
                                        callback |= matches!(
                                            a,
                                            RouteAction::Send { .. }
                                                | RouteAction::VarCall { .. }
                                                | RouteAction::CallRoute { .. }
                                                | RouteAction::Deploy { .. }
                                                | RouteAction::Effect { .. }
                                                | RouteAction::UpdateCode { .. }
                                        );
                                    });
                                    callback
                                })
                        })
                        .unwrap_or(true);
                    if callback {
                        self.invalidate_members(env);
                    }
                }
                RouteAction::Conditional {
                    condition,
                    then_actions,
                    else_actions,
                } => {
                    let (test, positive) = if let ExprKind::UnaryOp(UnaryOp::Not, inner) = &condition.kind {
                        (self.value(inner, env), false)
                    } else {
                        (self.value(condition, env), true)
                    };
                    if let Value::Boolean(b) = test {
                        let mut selected = env.clone();
                        let path = env.path.clone();
                        self.actions(
                            if b == positive {
                                then_actions
                            } else {
                                else_actions
                            },
                            &mut selected,
                            &path,
                            in_loop,
                        );
                        env.members = selected.members;
                        env.live = selected.live;
                        env.path = selected.path;
                        continue;
                    }
                    let branch =
                        if let Some((_, id)) = self.conditions.iter().find(|(v, _)| *v == test) {
                            *id
                        } else {
                            let id = self.next_id;
                            self.next_id += 1;
                            self.conditions.push((test, id));
                            id
                        };
                    let mut yes = env.clone();
                    let mut no = env.clone();
                    let mut yes_path = env.path.clone();
                    yes_path.push((branch, positive));
                    let mut no_path = env.path.clone();
                    no_path.push((branch, !positive));
                    if env.path.contains(&(branch, !positive)) {
                        yes.live = false;
                    } else {
                        self.actions(then_actions, &mut yes, &yes_path, in_loop);
                    }
                    if env.path.contains(&(branch, positive)) {
                        no.live = false;
                    } else {
                        self.actions(else_actions, &mut no, &no_path, in_loop);
                    }
                    env.live = yes.live || no.live;
                    env.path = if !yes.live {
                        no.path.clone()
                    } else if !no.live {
                        yes.path.clone()
                    } else {
                        yes.path
                            .iter()
                            .filter(|p| no.path.contains(p))
                            .copied()
                            .collect()
                    };
                    for member in &self.entity.members {
                        let a = yes.members.get(&member.name);
                        let b = no.members.get(&member.name);
                        let value = if !yes.live {
                            b.cloned()
                        } else if !no.live || a == b {
                            a.cloned()
                        } else {
                            None
                        };
                        env.members.insert(
                            member.name.clone(),
                            value.unwrap_or_else(|| self.fresh(Some(member.ty.clone()))),
                        );
                    }
                }
                RouteAction::For { pattern, body, .. } => {
                    let mut iteration = env.clone();
                    self.invalidate_members(&mut iteration);
                    let value = self.fresh(None);
                    self.bind(pattern, value, &mut iteration);
                    let iteration_path = env.path.clone();
                    self.actions(body, &mut iteration, &iteration_path, true);
                    self.invalidate_members(env);
                }
                RouteAction::OnRevert { action, .. } => {
                    let path = env.path.clone();
                    self.actions(std::slice::from_ref(action.as_ref()), env, &path, in_loop);
                }
                RouteAction::Rescue { action, .. } => {
                    let rescue_path = env.path.clone();
                    self.actions(
                        std::slice::from_ref(action.as_ref()),
                        env,
                        &rescue_path,
                        in_loop,
                    );
                }
                RouteAction::Return { .. }
                | RouteAction::Throw { .. }
                | RouteAction::ThrowCustom { .. } => env.live = false,
                RouteAction::VarCall { name, .. } => {
                    self.invalidate_members(env);
                    env.locals.insert(name.clone(), self.fresh(None));
                }
                RouteAction::Send { .. }
                | RouteAction::CallRoute { .. }
                | RouteAction::Effect { .. }
                | RouteAction::UpdateCode { .. } => self.invalidate_members(env),
                RouteAction::Emit { .. } => {}
            }
        }
    }
}

pub fn deployment_collisions(
    program: &Program,
    entity: &Entity,
    route: &Route,
) -> Vec<DeploymentCollision> {
    let mut flow = Flow {
        program,
        entity,
        next_id: 0,
        deployments: Vec::new(),
        conditions: Vec::new(),
    };
    let mut env = Environment {
        locals: HashMap::new(),
        members: HashMap::new(),
        live: true,
        path: Vec::new(),
    };
    for member in &entity.members {
        env.members
            .insert(member.name.clone(), flow.fresh(Some(member.ty.clone())));
    }
    for constant in &entity.constants {
        env.locals
            .insert(constant.name.clone(), flow.fresh(Some(constant.ty.clone())));
    }
    for param in &route.params {
        env.locals
            .insert(param.name.clone(), flow.fresh(Some(param.ty.clone())));
    }
    match &route.body {
        RouteBody::Unphased(actions) => {
            flow.transforms(route, None, &mut env);
            flow.actions(actions, &mut env, &[], false);
        }
        RouteBody::Phased(phases) | RouteBody::Mixed(phases, _) => {
            for phase in phases {
                flow.transforms(route, Some(&phase.name), &mut env);
                let path = env.path.clone();
                flow.actions(&phase.actions, &mut env, &path, false);
            }
            if let RouteBody::Mixed(_, actions) = &route.body {
                flow.transforms(route, None, &mut env);
                flow.actions(actions, &mut env, &[], false);
            }
        }
    }
    let mut result: Vec<DeploymentCollision> = Vec::new();
    for (i, a) in flow.deployments.iter().enumerate() {
        let mut possible = a.in_loop;
        let mut proven = false;
        for b in &flow.deployments[i + 1..] {
            if a.target != b.target
                || (!(a.in_loop && b.in_loop)
                    && a.path
                        .iter()
                        .any(|(id, choice)| b.path.contains(&(*id, !choice))))
            {
                continue;
            }
            possible = true;
            proven |= !a.in_loop && !b.in_loop && a.identity.is_some() && a.identity == b.identity;
        }
        if possible {
            if let Some(existing) = result.iter_mut().find(|r| r.target == a.target) {
                existing.proven |= proven;
            } else {
                result.push(DeploymentCollision {
                    target: a.target.clone(),
                    proven,
                });
            }
        }
    }
    result
}
