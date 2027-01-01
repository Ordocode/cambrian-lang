// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! Lean specification terms from the checked IR (P11b-6e-4).
//!
//! The spec emitters keep their statement shapes (`let w := …`, `__eK`
//! conjuncts); each specification *expression* they print is the checked
//! `TExpr` of that position, through the Lean checked printer with a
//! [`SpecFrame`] built from the emitter's `LeanExprCtx` (state term, world,
//! instance, peers) and the theorem's current `_result_N`.

use std::cell::RefCell;
use std::collections::{HashMap, HashSet};

use crate::ast::{Expr, Program};
use crate::codegen::lean::checked::{print_spec_term, SpecFrame};
use crate::codegen::lean::expr::LeanExprCtx;
use crate::ir::checked::CheckedSpec;

#[derive(Default)]
struct State {
    specs: HashMap<String, Vec<CheckedSpec>>,
    failing_pures: HashSet<String>,
    active: Option<Active>,
}

struct Active {
    owner: String,
    result: Option<String>,
}

thread_local! {
    static STATE: RefCell<State> = RefCell::new(State::default());
}

/// Check the specifications of `program` for this run of the spec emitter.
/// Always rechecked: a later program can live at the address of an earlier
/// one, so the address alone cannot tell two programs apart.
pub(crate) fn install(program: &Program) {
    STATE.with(|s| {
        let checked = crate::ir::checked::check_specs(program, crate::target::Domain::Evm);
        let mut specs: HashMap<String, Vec<CheckedSpec>> = HashMap::new();
        for spec in checked.specs {
            specs.entry(spec.owner.clone()).or_default().push(spec);
        }
        let failing_pures = program
            .pure_fns
            .iter()
            .filter(|f| crate::codegen::lean::expr::pure_fn_forces_fail(f, &program.pure_fns))
            .map(|f| f.name.clone())
            .collect();
        *s.borrow_mut() = State { specs, failing_pures, active: None };
    });
}

/// The theorem of `owner` (`test "name"`, …) is being printed.
pub(crate) struct ActiveGuard;

impl ActiveGuard {
    pub(crate) fn begin(owner: String) -> Self {
        STATE.with(|s| s.borrow_mut().active = Some(Active { owner, result: None }));
        ActiveGuard
    }
}

impl Drop for ActiveGuard {
    fn drop(&mut self) {
        STATE.with(|s| s.borrow_mut().active = None);
    }
}

/// `result` now names this binder (`_result_N`).
pub(crate) fn set_result(name: &str) {
    STATE.with(|s| {
        if let Some(a) = s.borrow_mut().active.as_mut() {
            a.result = Some(name.to_owned());
        }
    });
}

/// `expr` as a Lean term from its checked form, when it is a specification
/// position of the theorem being printed and the frame prints it.
pub(crate) fn print(expr: &Expr, ctx: &LeanExprCtx<'_>) -> Option<String> {
    print_as(expr, ctx, false)
}

/// `expr` as a Prop (C34): a specification predicate (`assume`, an `expect`
/// predicate, an invariant `check`).
pub(crate) fn print_prop(expr: &Expr, ctx: &LeanExprCtx<'_>) -> Option<String> {
    print_as(expr, ctx, true)
}

fn print_as(expr: &Expr, ctx: &LeanExprCtx<'_>, prop: bool) -> Option<String> {
    if ctx.type_ctx.use_predictable_profile {
        return None;
    }
    STATE.with(|s| {
        let s = s.borrow();
        let active = s.active.as_ref()?;
        let map_pin = |sp: &CheckedSpec| {
            matches!(&expr.kind, crate::ast::ExprKind::RecordConstruct(n, _) if n == "__HashMap")
                && sp.map_keys.keys().any(|(id, _)| *id == expr.id)
        };
        let (spec, e) = s.specs.get(&active.owner)?.iter().find_map(|sp| match sp.expr(expr.id) {
            Some(e) => Some((sp, Some(e))),
            None if sp.empty_map_pins.contains(&expr.id) || map_pin(sp) => Some((sp, None)),
            None => None,
        })?;
        let mut names = HashMap::new();
        if let Some(r) = &active.result {
            names.insert(crate::ast::EXPECT_RESULT_NAME.to_owned(), r.clone());
        }
        let mut instances = HashMap::new();
        for (binding, (entity, inst)) in ctx.deploy_bindings.iter().chain(&ctx.qualified_instances) {
            names.insert(binding.clone(), format!("({entity}.address {inst})"));
            instances.insert(binding.clone(), (entity.clone(), inst.clone()));
        }
        let storage_instances = ctx.qualified_instances.keys().cloned().collect();
        let frame = SpecFrame {
            names,
            state: ctx.state_var.clone(),
            instances,
            storage_instances,
            world: ctx.world_var.clone(),
            inst: ctx.instance_var.clone().unwrap_or_else(|| "inst".into()),
            trace_acc: ctx.trace_acc_var.clone(),
            queries_total: Default::default(),
        };
        let term = |t: &crate::ir::checked::TExpr| {
            let print = if prop { super::super::checked::print_spec_prop } else { print_spec_term };
            print(
                t,
                ctx.type_ctx.program,
                &ctx.entity.name,
                &spec.bindings,
                ctx.type_ctx.use_nat_numerics,
                ctx.type_ctx.overflow_panic,
                &s.failing_pures,
                &frame,
            )
            .ok()
        };
        match e {
            Some(e) => term(e),
            // A map-literal pin `{ k => v, .. }`: the map with each row inserted.
            None => {
                if spec.empty_map_pins.contains(&expr.id) {
                    return Some("Cambrian.AddressMap.empty".into());
                }
                let crate::ast::ExprKind::RecordConstruct(_, pairs) = &expr.kind else { return None };
                let mut acc = "Cambrian.AddressMap.empty".to_string();
                for (key, value) in pairs {
                    let k = term(spec.map_keys.get(&(expr.id, key.clone()))?)?;
                    let v = term(spec.expr(value.id)?)?;
                    acc = format!("(Cambrian.AddressMap.insert {acc} {k} {v})");
                }
                Some(acc)
            }
        }
    })
}

/// A context-field pin (`msg { .. }`, `sys { .. }`, `ctx { .. }`) at the Lean
/// type of the field it seeds: the Cambrian value is a `U256` (C42) while the
/// model stores `BitVec 64` clocks and block numbers. A literal is written at
/// the field type; another value is narrowed (`castWidth`, or `BitVec.ofNat`
/// under `nat` numerics). Falls back to the legacy printer (predictable profile).
pub(crate) fn print_context_field(expr: &Expr, ctx: &LeanExprCtx<'_>, lean_ty: &str) -> String {
    let typed = STATE.with(|s| {
        let s = s.borrow();
        let active = s.active.as_ref()?;
        let (_, e) = s.specs.get(&active.owner)?.iter().find_map(|sp| Some((sp, sp.expr(expr.id)?)))?;
        Some(e.clone())
    });
    let term = print(expr, ctx);
    match (typed, term) {
        (Some(e), Some(_)) if matches!(&e.kind, crate::ir::checked::TExprKind::Int { negative: false, .. }) => {
            let crate::ir::checked::TExprKind::Int { value, .. } = &e.kind else { unreachable!() };
            format!("({} : {lean_ty})", value.to_display_decimal())
        }
        (Some(e), Some(t)) => {
            let nat = ctx.type_ctx.use_nat_numerics;
            let same = match &e.ty {
                crate::ir::ty::Ty::Scalar(crate::ir::ty::Scalar::Address) | crate::ir::ty::Ty::TypedAddress(_) => lean_ty == "Cambrian.Address",
                _ => !nat && lean_ty == "Cambrian.U256",
            };
            match lean_ty.strip_prefix("BitVec ") {
                _ if same => t,
                Some(w) if nat => format!("(BitVec.ofNat {w} {t})"),
                Some(w) => format!("(Cambrian.castWidth {w} {t})"),
                None if nat && lean_ty == "Cambrian.U256" => format!("(BitVec.ofNat 256 {t})"),
                None => t,
            }
        }
        _ => crate::codegen::lean::expr::gen_expr(expr, ctx),
    }
}

/// The Lean type of a `msg { .. }` field in `Cambrian.MsgCtx`.
pub(crate) fn msg_field_lean_type(field: &str) -> &'static str {
    match field {
        "sender" | "origin" => "Cambrian.Address",
        _ => "Cambrian.U256",
    }
}

/// The key list of a map-literal pin `{ k => v, .. }`, in source order with
/// repeats dropped (`pushKeyIfNew`), as a member that keeps `<m>_keys` must
/// start (P11b-6f).
pub(crate) fn print_map_pin_keys(expr: &Expr, ctx: &LeanExprCtx<'_>) -> Option<String> {
    if ctx.type_ctx.use_predictable_profile {
        return None;
    }
    if STATE.with(|s| {
        let s = s.borrow();
        s.active.as_ref().and_then(|a| s.specs.get(&a.owner))
            .is_some_and(|specs| specs.iter().any(|sp| sp.empty_map_pins.contains(&expr.id)))
    }) {
        return Some("[]".into());
    }
    let crate::ast::ExprKind::RecordConstruct(name, pairs) = &expr.kind else { return None };
    if name != "__HashMap" {
        return None;
    }
    STATE.with(|s| {
        let s = s.borrow();
        let active = s.active.as_ref()?;
        let spec = s.specs.get(&active.owner)?.iter().find(|sp| sp.map_keys.keys().any(|(id, _)| *id == expr.id))?;
        let frame = SpecFrame {
            names: HashMap::new(),
            state: ctx.state_var.clone(),
            instances: HashMap::new(),
            storage_instances: Default::default(),
            world: ctx.world_var.clone(),
            inst: ctx.instance_var.clone().unwrap_or_else(|| "inst".into()),
            trace_acc: ctx.trace_acc_var.clone(),
            queries_total: Default::default(),
        };
        let mut acc = "[]".to_string();
        for (key, _) in pairs {
            let k = print_spec_term(
                spec.map_keys.get(&(expr.id, key.clone()))?,
                ctx.type_ctx.program,
                &ctx.entity.name,
                &spec.bindings,
                ctx.type_ctx.use_nat_numerics,
                ctx.type_ctx.overflow_panic,
                &s.failing_pures,
                &frame,
            )
            .ok()?;
            acc = format!("(Cambrian.AddressMap.pushKeyIfNew {acc} {k})");
        }
        Some(acc)
    })
}

/// A specification predicate: a Prop from the checked spec on the default
/// profile (C34); the legacy printer's term on the predictable profile.
pub(crate) fn prop_term(expr: &Expr, ctx: &LeanExprCtx<'_>) -> String {
    print_prop(expr, ctx).unwrap_or_else(|| crate::codegen::lean::expr::gen_expr(expr, ctx))
}

/// The address literals of the statement being printed (its checked specs of
/// `entity`), for the distinctness premises (`spec_addresses`).
pub(crate) fn active_address_literals(entity: &str) -> Vec<cambrian_core::U256> {
    STATE.with(|s| {
        let s = s.borrow();
        let Some(active) = s.active.as_ref() else { return Vec::new() };
        let Some(specs) = s.specs.get(&active.owner) else { return Vec::new() };
        crate::analysis::scenario_addresses::address_literals(
            specs.iter().filter(|sp| sp.subject.as_deref().is_none_or(|e| e == entity)),
        )
    })
}
