// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! Dependency order for top-level `pure fn` declarations.
//!
//! Lean has no forward references outside `mutual`, so a `pure fn` must be
//! emitted after everything it calls. Records and enums were already ordered
//! this way; pure fns were emitted in source order, which happens to work
//! only while every call points backwards. It stopped working the moment a
//! project imported a library: the importer's functions are parsed first and
//! call into definitions that land hundreds of lines below them.

use std::collections::{BTreeSet, HashSet};

use crate::ast::{is_init_route, Entity, Expr, ExprKind, Program, PureFn, Route, RouteAction, TestStep};
use crate::graph;

use super::call_graph::{cross_entity_target, same_entity_callees};
use super::route_facts::{walk_action_root_exprs, walk_expr_children};
use super::walk::for_each_route_action;

fn collect(expr: &Expr, universe: &HashSet<&str>, self_name: &str, out: &mut Vec<String>) {
    if let ExprKind::FnCall(name, _) = &expr.kind {
        if universe.contains(name.as_str()) && name != self_name && !out.contains(name) {
            out.push(name.clone());
        }
    }
    walk_expr_children(expr, &mut |child| collect(child, universe, self_name, out));
}

/// Pure-fn callees of `f`, restricted to the top-level universe.
pub fn pure_fn_callees(f: &PureFn, universe: &HashSet<&str>) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    collect(&f.body, universe, &f.name, &mut out);
    out
}

/// Top-level pure fns in callee-first order.
///
/// Mutual recursion keeps source order for the cycle (the back edge is
/// dropped, matching `order_type_items`) — Lean needs a `mutual` block for
/// that shape, which is a separate concern from plain forward references.
pub fn order_pure_fns(pure_fns: &[PureFn]) -> Vec<&PureFn> {
    let universe: HashSet<&str> = pure_fns.iter().map(|f| f.name.as_str()).collect();
    let names: Vec<String> = pure_fns.iter().map(|f| f.name.clone()).collect();
    let by_name = graph::index_map(&names);
    let callees: Vec<Vec<usize>> = pure_fns
        .iter()
        .map(|f| {
            pure_fn_callees(f, &universe)
                .into_iter()
                .filter_map(|name| by_name.get(&name).copied())
                .collect()
        })
        .collect();

    graph::dfs_topo(pure_fns.len(), |idx| callees[idx].clone())
        .into_iter()
        .filter_map(|idx| pure_fns.get(idx))
        .collect()
}

/// The pure fns a spec statement of `owner` can evaluate, callee-first: those
/// its own expressions (`exprs`, and the ones in `body`) call, and those of
/// the routes it runs with everything those routes call. The harness deploys
/// `owner`, so its init route counts. A self-recursive pure fn is left out.
pub(crate) fn spec_pure_fns<'a>(
    program: &'a Program,
    owner: &Entity,
    exprs: &[&Expr],
    body: &[TestStep],
) -> Vec<&'a str> {
    if program.pure_fns.is_empty() {
        return Vec::new();
    }
    let mut calls = CallNames::default();
    exprs.iter().for_each(|e| calls.visit(e));
    body.iter().flat_map(crate::validate::step_expressions).for_each(|e| calls.visit(e));

    let init_of = |entity: &str| {
        let e = program.entities.iter().find(|e| e.name == entity)?;
        Some((e.name.clone(), e.routes.iter().find(|r| is_init_route(r))?.name.clone()))
    };
    let mut work: Vec<(String, String)> = init_of(&owner.name).into_iter().collect();
    for step in body {
        match step {
            TestStep::DeployPeer { entity, .. } => work.extend(init_of(entity)),
            TestStep::Call { target, route, .. } => {
                let bound = target.as_ref().and_then(|t| {
                    body.iter().find_map(|s| match s {
                        TestStep::DeployPeer { binding, entity, .. } if binding == t => Some(entity.clone()),
                        _ => None,
                    })
                });
                work.push((bound.unwrap_or_else(|| owner.name.clone()), route.clone()));
            }
            _ => {}
        }
    }
    let mut routes: HashSet<(String, String)> = HashSet::new();
    while let Some(at) = work.pop() {
        if !routes.insert(at.clone()) {
            continue;
        }
        let Some(entity) = program.entities.iter().find(|e| e.name == at.0) else { continue };
        let Some(route) = entity.routes.iter().find(|r| r.name == at.1) else { continue };
        calls.visit_route(entity, route);
        work.extend(same_entity_callees(program, entity, route).into_iter().map(|r| (entity.name.clone(), r)));
        for_each_route_action(&route.body, |action| {
            let Some(target) = cross_entity_target(action, entity, route, program, true) else { return };
            match action {
                RouteAction::Send { message: Some(m), .. } | RouteAction::VarCall { message: m, .. } => {
                    work.push((target, m.clone()))
                }
                _ => work.extend(init_of(&target)),
            }
        });
    }

    // Close over the bodies of the pure fns and macros called.
    let mut seen: HashSet<String> = HashSet::new();
    while let Some(name) = calls.0.iter().find(|n| !seen.contains(*n)).cloned() {
        seen.insert(name.clone());
        program.pure_fns.iter().filter(|f| f.name == name).for_each(|f| calls.visit(&f.body));
        for e in program.entities.iter().filter(|e| routes.iter().any(|(n, _)| *n == e.name)) {
            e.macros.iter().filter(|m| m.name == name).for_each(|m| calls.visit(&m.body));
        }
    }
    order_pure_fns(&program.pure_fns)
        .into_iter()
        .filter(|f| seen.contains(&f.name))
        .filter(|f| {
            let mut own = CallNames::default();
            own.visit(&f.body);
            !own.0.contains(&f.name)
        })
        .map(|f| f.name.as_str())
        .collect()
}

/// Names of the functions and macros called by the expressions visited.
#[derive(Default)]
struct CallNames(BTreeSet<String>);

impl CallNames {
    fn visit(&mut self, expr: &Expr) {
        if let ExprKind::FnCall(name, _) | ExprKind::MacroRef(name, _) = &expr.kind {
            self.0.insert(name.clone());
        }
        walk_expr_children(expr, &mut |child| self.visit(child));
    }

    /// The guards and actions of `route`, and the member transforms it runs.
    fn visit_route(&mut self, entity: &Entity, route: &Route) {
        for from in &route.from_clauses {
            from.args.iter().chain(&from.with_params).for_each(|e| self.visit(e));
        }
        route.where_clauses.iter().for_each(|w| self.visit(&w.condition));
        for_each_route_action(&route.body, |action| walk_action_root_exprs(action, &mut |e| self.visit(e)));
        for transform in entity.members.iter().flat_map(|m| &m.transforms) {
            if transform.route_name == route.name {
                self.visit(&transform.body);
            }
        }
    }
}
