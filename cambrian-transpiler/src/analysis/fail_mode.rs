// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! The Lean fail-mode fact: whether a route's Lean lowering returns
//! `Cambrian.RouteResult` under the project's Lean settings. Lean codegen,
//! L5, L9 and L11 read this one predicate, so validation and emission
//! cannot disagree about which routes can fail.

use std::collections::HashSet;

use crate::ast::{Entity, Expr, Pattern, Program, PureFn, Route, RouteAction, RouteBody};
use crate::codegen::lean::expr::{
    expr_forces_fail_surface_with_nat, expr_has_checked_binop, expr_has_checked_math_call,
    expr_has_vec_list_index,
};

/// `project.yaml` Lean settings that change what the Lean target can model.
/// Single-file mode and the default `check_target_compat` use the defaults.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LeanSettings {
    /// `lean.emission_profile: predictable`.
    pub predictable: bool,
    /// `lean.numerics: overflow-panic`.
    pub overflow_panic: bool,
    /// `lean.numerics: nat` (explicit, or the project default outside the
    /// predictable profile, and single-file mode).
    pub nat: bool,
}

impl Default for LeanSettings {
    fn default() -> Self {
        Self { predictable: false, overflow_panic: false, nat: true }
    }
}

impl LeanSettings {
    pub fn from_config(config: &crate::project::ProjectConfig) -> Self {
        Self {
            predictable: crate::codegen::lean::lean_use_predictable_profile(config),
            overflow_panic: crate::codegen::lean::lean_use_overflow_panic(config),
            nat: crate::codegen::lean::lean_use_nat_numerics(config),
        }
    }
}

/// True when the Lean lowering of `route` can fail under `settings`: a
/// `where` / `from` / `throw` / `deploy` / value transfer, an unrescued
/// extern or failing cross-entity send, dynamic dispatch, a `Vec` index,
/// checked arithmetic under `overflow-panic` (including a `std::math` result
/// outside its operand type),
/// division or narrowing under BitVec numerics, a refutable `let some` /
/// `let none` (C48), or a same-entity `call` of such a route.
///
/// Cross-entity sends close over callees under this full predicate, so a
/// failure any number of hops away makes every caller fail-mode. Both
/// emission profiles print routes through the checked printer, so the fact
/// is the same for both (P11b-6c).
pub fn lean_route_fail_mode(
    program: &Program,
    entity: &Entity,
    route: &Route,
    settings: LeanSettings,
) -> bool {
    rec(program, entity, route, settings, &mut HashSet::new())
}

fn rec(
    program: &Program,
    entity: &Entity,
    route: &Route,
    settings: LeanSettings,
    visiting: &mut HashSet<String>,
) -> bool {
    if !visiting.insert(format!("{}::{}", entity.name, route.name)) {
        return false;
    }
    if super::route_can_fail_evm_lean(entity, route)
        || super::route_has_unrescued_extern_send(program, entity, route)
        || super::route_has_unrescued_failing_cross_send(program, entity, route)
    {
        return true;
    }
    if super::route_has_unrescued_cross_send_to(program, entity, route, &mut |e, r| {
            rec(program, e, r, settings, visiting)
        })
    {
        return true;
    }
    if super::route_has_dynamic_dispatch(program, entity, route)
        || (settings.overflow_panic && route_has_checked_arith(entity, route))
        || route_has_div0_or_narrow(program, entity, route, settings.nat)
        || route_has_vec_oob_index(entity, route)
        || route_has_checked_index(program, entity, route)
        || super::route_has_value_bearing_transfer(program, entity, route)
        || route_has_refutable_let(route)
        || (settings.overflow_panic && !settings.nat && route_has_checked_math_call(route))
        || (settings.overflow_panic && !settings.nat && route_has_checked_math_builtin(program, entity, route))
        || (settings.overflow_panic
            && !settings.nat
            && !settings.predictable
            && checked_route_any(program, entity, route, true, &checked_math_overflows))
        || (!settings.nat && route_has_checked_value_conversion(program, entity, route, settings))
    {
        return true;
    }
    call_callees_fail(program, entity, &route.body, settings, visiting)
}

/// Under BitVec numerics, on the checked route: a lossy explicit integer
/// cast (checked by value, including sign changes into 256-bit and `usize`
/// targets, which the AST narrowing test does not see) or a signed negation
/// under `overflow-panic`. Member transforms are not on the checked printer.
fn route_has_checked_value_conversion(program: &Program, entity: &Entity, route: &Route, settings: LeanSettings) -> bool {
    use crate::ir::checked::{action_exprs, Guard, TExpr, TExprKind};
    let Some(checked) = crate::ir::checked::check_one_route(program, crate::target::Domain::Evm, entity, route) else {
        return false;
    };
    fn fails(e: &TExpr, overflow_panic: bool) -> bool {
        let here = match &e.kind {
            TExprKind::Cast(c, _) => c.integer_is_lossless() == Some(false),
            TExprKind::Unary(crate::ast::UnaryOp::Neg, x) => {
                overflow_panic && x.ty.integer(crate::target::Domain::Evm).is_some_and(|(_, s)| s)
            }
            _ => false,
        };
        here || e.children().into_iter().any(|c| fails(c, overflow_panic))
    }
    let mut exprs = Vec::new();
    let guards = checked.guards.iter().chain(checked.phases.iter().flat_map(|p| &p.guards));
    for g in guards {
        if let Guard::Where { cond, .. } = g {
            exprs.push(cond);
        }
    }
    for p in &checked.phases {
        action_exprs(&p.actions, &mut exprs);
    }
    exprs.into_iter().any(|e| fails(e, settings.overflow_panic))
}

/// On the checked route: an index into a `Vec` or `bytes` anywhere (a
/// parameter, a `let`, a nested literal or comprehension, a transform), which
/// reverts when out of range. The checked printer lifts each one.
fn route_has_checked_index(program: &Program, entity: &Entity, route: &Route) -> bool {
    use crate::ir::checked::TExprKind;
    checked_route_any(program, entity, route, true, &|e| matches!(e.kind, TExprKind::VecIndex(..)))
}

/// On the checked route, macros inlined: a `std::math` call that fails under
/// BitVec `overflow-panic` (the source-level test does not see into macros).
fn route_has_checked_math_builtin(program: &Program, entity: &Entity, route: &Route) -> bool {
    use crate::analysis::builtin_registry::{BuiltinId, MathFn};
    use crate::ir::checked::{Callee, TExprKind};
    checked_route_any(program, entity, route, false, &|e| {
        matches!(&e.kind, TExprKind::Call(Callee::Builtin(BuiltinId::Math(
            MathFn::Pow | MathFn::Abs | MathFn::MulDiv | MathFn::MulDivMod
        )), _))
    })
}

/// A `std::math` result the checked printer lifts under BitVec `overflow-panic`
/// because it may not fit: a 256-bit `pow` or signed `abs`, or a result
/// converted back to a narrower operand type. (`muldiv` / `muldivmod` can fail under both BitVec
/// numerics: they divide.)
pub(crate) fn checked_math_overflows(e: &crate::ir::checked::TExpr) -> bool {
    use crate::analysis::builtin_registry::{BuiltinId, MathFn};
    use crate::ir::checked::{Callee, Conversion, TExprKind};
    match &e.kind {
        TExprKind::Convert(Conversion::Check, _) => true,
        TExprKind::Call(Callee::Builtin(BuiltinId::Math(MathFn::Pow)), args) => !literal_power_fits(args),
        TExprKind::Call(Callee::Builtin(BuiltinId::Math(MathFn::Abs)), args) => abs_may_overflow(args),
        _ => false,
    }
}

/// Whether the operand of a 256-bit `abs` can be the smallest `int256`: not an
/// unsigned one, one widened from a narrower type, or another literal.
pub(crate) fn abs_may_overflow(args: &[crate::ir::checked::TExpr]) -> bool {
    use crate::ir::checked::{Conversion, TExprKind};
    use crate::target::Domain;
    let [x] = args else { return false };
    if !x.ty.integer(Domain::Evm).is_some_and(|(_, signed)| signed) {
        return false;
    }
    match &x.kind {
        TExprKind::Int { value, negative } => *negative && *value > cambrian_core::U256::MAX / cambrian_core::U256::from_u64(2),
        TExprKind::Convert(Conversion::Widen, from) => from.ty.integer(Domain::Evm).is_none_or(|(bits, _)| bits >= 256),
        TExprKind::Cast(c, from) if c.integer_is_lossless() == Some(true) => {
            from.ty.integer(Domain::Evm).is_none_or(|(bits, _)| bits >= 256)
        }
        _ => true,
    }
}

/// `pow` of literals whose power fits 256 bits (`pow(10, 18)`): it cannot fail,
/// so a member default or a total `pure fn` may use it.
pub(crate) fn literal_power_fits(args: &[crate::ir::checked::TExpr]) -> bool {
    use crate::ir::checked::TExprKind::Int;
    use cambrian_core::U256;
    let [base, exp] = args else { return false };
    let (Int { value: base, negative: false }, Int { value: exp, negative: false }) = (&base.kind, &exp.kind) else {
        return false;
    };
    if *base <= U256::ONE {
        return true;
    }
    let mut power = U256::ONE;
    let mut left = *exp;
    while !left.is_zero() {
        // Doubles at least, so a power that does not fit stops the loop early.
        if power > U256::MAX / *base {
            return false;
        }
        power = power.wrapping_mul(*base);
        left = left - U256::ONE;
    }
    true
}

/// Whether a node `hit` accepts occurs in the checked route's guards and
/// actions (and, with `transforms`, its member transforms).
fn checked_route_any(
    program: &Program,
    entity: &Entity,
    route: &Route,
    transforms: bool,
    hit: &dyn Fn(&crate::ir::checked::TExpr) -> bool,
) -> bool {
    use crate::ir::checked::{action_exprs, Guard, TExpr, Update};
    use crate::ir::place::StorageOp;
    let Some(checked) = crate::ir::checked::check_one_route(program, crate::target::Domain::Evm, entity, route) else {
        return false;
    };
    fn any(e: &TExpr, hit: &dyn Fn(&TExpr) -> bool) -> bool {
        hit(e) || e.children().into_iter().any(|c| any(c, hit))
    }
    let mut exprs = Vec::new();
    for g in checked.guards.iter().chain(checked.phases.iter().flat_map(|p| &p.guards)) {
        if let Guard::Where { cond, .. } = g {
            exprs.push(cond);
        }
    }
    for p in &checked.phases {
        action_exprs(&p.actions, &mut exprs);
        if !transforms {
            continue;
        }
        for t in &p.transforms {
            match &t.update {
                Update::Value(e) | Update::Push(e) => exprs.push(e),
                Update::Map(ops) => {
                    for op in ops {
                        op.walk(&mut |op| match op {
                            StorageOp::MapInsert(_, k, v) | StorageOp::MapUpdate(_, k, v) => exprs.extend([k, v]),
                            StorageOp::MapRemove(_, e)
                            | StorageOp::Entry(_, e, _)
                            | StorageOp::Alias(_, e, _)
                            | StorageOp::Let(_, e, _)
                            | StorageOp::If(e, ..) => exprs.push(e),
                            StorageOp::MapClear(_) => {}
                        });
                    }
                }
            }
        }
    }
    exprs.into_iter().any(|e| any(e, hit))
}

fn call_callees_fail(
    program: &Program,
    entity: &Entity,
    body: &RouteBody,
    settings: LeanSettings,
    visiting: &mut HashSet<String>,
) -> bool {
    fn walk(
        action: &RouteAction,
        program: &Program,
        entity: &Entity,
        settings: LeanSettings,
        visiting: &mut HashSet<String>,
    ) -> bool {
        match action {
            RouteAction::CallRoute { name, .. } => entity
                .routes
                .iter()
                .find(|r| r.name == *name)
                .is_some_and(|target| rec(program, entity, target, settings, visiting)),
            RouteAction::Conditional { then_actions, else_actions, .. } => then_actions
                .iter()
                .chain(else_actions)
                .any(|a| walk(a, program, entity, settings, visiting)),
            RouteAction::For { body, .. } => {
                body.iter().any(|a| walk(a, program, entity, settings, visiting))
            }
            _ => false,
        }
    }
    let actions: Vec<&RouteAction> = match body {
        RouteBody::Unphased(actions) => actions.iter().collect(),
        RouteBody::Phased(phases) => phases.iter().flat_map(|p| &p.actions).collect(),
        RouteBody::Mixed(phases, trailing) => {
            phases.iter().flat_map(|p| &p.actions).chain(trailing).collect()
        }
    };
    actions
        .into_iter()
        .any(|a| walk(a, program, entity, settings, visiting))
}

fn route_has_checked_math_call(route: &Route) -> bool {
    let mut found = false;
    super::walk::for_each_route_action(&route.body, |action| {
        super::walk::for_each_action_root_expr(action, |e| found |= expr_has_checked_math_call(e));
    });
    found
}

fn route_has_refutable_let(route: &Route) -> bool {
    let mut found = false;
    super::walk::for_each_route_action(&route.body, |action| {
        found |= matches!(action, RouteAction::Let { pattern: Pattern::Some(_) | Pattern::None, .. });
    });
    found
}

fn route_has_vec_oob_index(entity: &Entity, route: &Route) -> bool {
    route.body.all_actions().into_iter().any(|action| match action {
        RouteAction::Let { value, .. } => expr_has_vec_list_index(value, entity),
        RouteAction::Return { values } => {
            values.iter().any(|v| expr_has_vec_list_index(v, entity))
        }
        _ => false,
    })
}

pub fn route_has_checked_arith(entity: &Entity, route: &Route) -> bool {
    let transforms = entity
        .members
        .iter()
        .flat_map(|m| &m.transforms)
        .filter(|tr| tr.route_name == route.name)
        .any(|tr| expr_has_checked_binop(&tr.body));
    transforms
        || route.body.all_actions().into_iter().any(|action| match action {
            RouteAction::Let { value, .. } => expr_has_checked_binop(value),
            RouteAction::Return { values } => values.iter().any(expr_has_checked_binop),
            _ => false,
        })
}

/// Member transforms and route actions whose expressions (transitively)
/// force a fail surface: `/`, narrowing `as`, failing `pure fn` calls.
pub fn route_has_div0_or_narrow(program: &Program, entity: &Entity, route: &Route, nat: bool) -> bool {
    let pures = program.pure_fns.as_slice();
    let transforms = entity
        .members
        .iter()
        .flat_map(|m| &m.transforms)
        .filter(|tr| tr.route_name == route.name)
        .any(|tr| expr_forces_fail_surface_with_nat(&tr.body, pures, nat));
    transforms
        || route
            .body
            .all_actions()
            .into_iter()
            .any(|action| action_has_div0_or_narrow(action, pures, nat))
}

fn action_has_div0_or_narrow(action: &RouteAction, pures: &[PureFn], nat: bool) -> bool {
    let expr = |e: &Expr| expr_forces_fail_surface_with_nat(e, pures, nat);
    match action {
        RouteAction::Let { value, .. } => expr(value),
        RouteAction::Return { values } => values.iter().any(expr),
        RouteAction::Conditional { condition, then_actions, else_actions } => {
            expr(condition)
                || then_actions
                    .iter()
                    .chain(else_actions)
                    .any(|a| action_has_div0_or_narrow(a, pures, nat))
        }
        RouteAction::Send { args, dest, .. } | RouteAction::VarCall { args, dest, .. } => {
            args.iter().any(expr) || expr(dest)
        }
        RouteAction::For { body, .. } => {
            body.iter().any(|a| action_has_div0_or_narrow(a, pures, nat))
        }
        _ => false,
    }
}
