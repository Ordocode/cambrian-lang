// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! Cross-entity `Entity.CONST` lowering for EVM (LG-014 / U5).
//!
//! Foundry harness and entity `.sol` route bodies cannot reference
//! `OtherEntity.CONST` directly — emit per-entity `library __cam_const_*`.

use crate::analysis::walk::{for_each_action_root_expr, for_each_route_action};
use crate::ast::{
    Entity, Expr, ExprKind, InvariantDecl, Member, Program, Route, RouteBody, TestStep,
};
use crate::codegen::solidity::core::ctx::EvmCtx;
use crate::codegen::solidity::core::scratch::EmitScratch;
use crate::codegen::solidity::core::types::sol_type_entity;
use std::cell::RefCell;
use std::collections::{HashMap, HashSet};

pub fn foreign_const_library_name(entity: &str) -> String {
    crate::codegen::solidity::core::types::helper_name(&format!("__cam_const_{}", entity))
}

fn walk_expr_subtrees(expr: &Expr, visit: &mut dyn FnMut(&Expr)) {
    visit(expr);
    match &expr.kind {
        ExprKind::BinOp(l, _, r) | ExprKind::Index(l, r) | ExprKind::Range(l, r) | ExprKind::Let(_, l, r) => {
            walk_expr_subtrees(l, visit);
            walk_expr_subtrees(r, visit);
        }
        ExprKind::UnaryOp(_, e)
        | ExprKind::Some(e)
        | ExprKind::Cast(e, _)
        | ExprKind::FieldAccess(e, _)
        | ExprKind::Closure(_, e) => walk_expr_subtrees(e, visit),
        ExprKind::MethodCall(recv, _, args) => {
            walk_expr_subtrees(recv, visit);
            for a in args {
                walk_expr_subtrees(a, visit);
            }
        }
        ExprKind::FnCall(_, args) | ExprKind::NamespacedCall { args, .. } => {
            for a in args {
                walk_expr_subtrees(a, visit);
            }
        }
        ExprKind::If(c, t, e) => {
            walk_expr_subtrees(c, visit);
            walk_expr_subtrees(t, visit);
            if let Some(e) = e {
                walk_expr_subtrees(e, visit);
            }
        }
        ExprKind::Block(items) | ExprKind::ArrayLit(items) | ExprKind::Tuple(items) => {
            for e in items {
                walk_expr_subtrees(e, visit);
            }
        }
        ExprKind::RecordConstruct(_, fields) | ExprKind::RecordUpdate(_, fields) => {
            for (_, e) in fields {
                walk_expr_subtrees(e, visit);
            }
        }
        ExprKind::Match(scrut, arms) => {
            walk_expr_subtrees(scrut, visit);
            for arm in arms {
                walk_expr_subtrees(&arm.body, visit);
            }
        }
        ExprKind::EnumVariantWithData(_, _, args) | ExprKind::MacroRef(_, args) => {
            for a in args {
                walk_expr_subtrees(a, visit);
            }
        }
        _ => {}
    }
}

/// Record every qualified `Entity.CONST` field access in `expr`.
pub fn note_entity_const_refs_in_expr(expr: &Expr, ctx: &EvmCtx, out: &mut HashSet<(String, String)>) {
    walk_expr_subtrees(expr, &mut |e| {
        if let ExprKind::FieldAccess(base, field) = &e.kind {
            if let ExprKind::Ident(ent) = &base.as_ref().kind {
                if ctx.entity_has_const(ent, field) {
                    out.insert((ent.clone(), field.clone()));
                }
            }
        }
    });
}

fn note_entity_const_refs_in_route(route: &Route, ctx: &EvmCtx, out: &mut HashSet<(String, String)>) {
    for wc in &route.where_clauses {
        note_entity_const_refs_in_expr(&wc.condition, ctx, out);
        for a in &wc.error_args {
            note_entity_const_refs_in_expr(a, ctx, out);
        }
    }
    for fc in &route.from_clauses {
        for a in &fc.args {
            note_entity_const_refs_in_expr(a, ctx, out);
        }
        if let Some(wp) = &fc.with_params {
            note_entity_const_refs_in_expr(wp, ctx, out);
        }
        for a in &fc.error_args {
            note_entity_const_refs_in_expr(a, ctx, out);
        }
    }
    match &route.body {
        RouteBody::Phased(phases) => {
            for phase in phases {
                for wc in &phase.where_clauses {
                    note_entity_const_refs_in_expr(&wc.condition, ctx, out);
                    for a in &wc.error_args {
                        note_entity_const_refs_in_expr(a, ctx, out);
                    }
                }
            }
        }
        _ => {}
    }
    for_each_route_action(&route.body, |action| {
        for_each_action_root_expr(action, |e| note_entity_const_refs_in_expr(e, ctx, out));
    });
}

fn note_entity_const_refs_in_member(member: &Member, ctx: &EvmCtx, out: &mut HashSet<(String, String)>) {
    if let Some(default) = &member.default_value {
        note_entity_const_refs_in_expr(default, ctx, out);
    }
    for tr in &member.transforms {
        note_entity_const_refs_in_expr(&tr.body, ctx, out);
    }
}

/// Foreign-entity constants referenced from an entity contract body.
pub fn collect_foreign_const_refs_in_entity(
    entity: &Entity,
    ctx: &EvmCtx,
) -> HashSet<(String, String)> {
    let mut refs = HashSet::new();
    for route in &entity.routes {
        note_entity_const_refs_in_route(route, ctx, &mut refs);
    }
    for member in &entity.members {
        note_entity_const_refs_in_member(member, ctx, &mut refs);
    }
    for c in &entity.constants {
        note_entity_const_refs_in_expr(&c.value, ctx, &mut refs);
    }
    refs.retain(|(ent, _)| ent != &entity.name);
    refs
}

pub fn collect_entity_const_refs_in_steps(
    steps: &[TestStep],
    ctx: &EvmCtx,
    out: &mut HashSet<(String, String)>,
) {
    for step in steps {
        match step {
            TestStep::SetContext { fields, .. } => {
                for (_, e) in fields {
                    note_entity_const_refs_in_expr(e, ctx, out);
                }
            }
            TestStep::SetRegistry {
                code_hash,
                code_depth,
                wasm_hash,
                ..
            } => {
                note_entity_const_refs_in_expr(code_hash, ctx, out);
                note_entity_const_refs_in_expr(code_depth, ctx, out);
                note_entity_const_refs_in_expr(wasm_hash, ctx, out);
            }
            TestStep::Let { value, .. } => {
                note_entity_const_refs_in_expr(value, ctx, out);
            }
            TestStep::Call { args, .. } => {
                for a in args {
                    note_entity_const_refs_in_expr(a, ctx, out);
                }
            }
            TestStep::DeployPeer { args, init_state, .. } => {
                for a in args {
                    note_entity_const_refs_in_expr(a, ctx, out);
                }
                for (_, e) in init_state {
                    note_entity_const_refs_in_expr(e, ctx, out);
                }
            }
            TestStep::ExpectState { fields, .. } => {
                for (_, e) in fields {
                    note_entity_const_refs_in_expr(e, ctx, out);
                }
            }
            TestStep::ExpectReturn { value } => {
                note_entity_const_refs_in_expr(value, ctx, out);
            }
            TestStep::ExpectReturnTuple { values } => {
                for v in values {
                    note_entity_const_refs_in_expr(v, ctx, out);
                }
            }
            TestStep::ExpectReturnLens { value, .. } => {
                note_entity_const_refs_in_expr(value, ctx, out);
            }
            TestStep::ExpectPred { cond } => {
                note_entity_const_refs_in_expr(cond, ctx, out);
            }
            TestStep::ExpectEmit { args, .. } => {
                for a in args {
                    note_entity_const_refs_in_expr(a, ctx, out);
                }
            }
            TestStep::Assume { cond } => {
                note_entity_const_refs_in_expr(cond, ctx, out);
            }
            TestStep::Bound { lo, hi, .. } => {
                note_entity_const_refs_in_expr(lo, ctx, out);
                note_entity_const_refs_in_expr(hi, ctx, out);
            }
            TestStep::SkipIf { cond } => {
                note_entity_const_refs_in_expr(cond, ctx, out);
            }
            TestStep::AdvanceTime { secs } => {
                note_entity_const_refs_in_expr(secs, ctx, out);
            }
            _ => {}
        }
    }
}

pub fn collect_entity_const_refs_for_invariant(
    inv: &InvariantDecl,
    ctx: &EvmCtx,
) -> HashSet<(String, String)> {
    let mut refs = HashSet::new();
    for check in &inv.checks {
        note_entity_const_refs_in_expr(check, ctx, &mut refs);
    }
    for binding in &inv.track {
        note_entity_const_refs_in_expr(&binding.value, ctx, &mut refs);
    }
    for q in &inv.derived {
        for step in &q.body {
            if let TestStep::Let { value, .. } = step {
                note_entity_const_refs_in_expr(value, ctx, &mut refs);
            }
        }
        note_entity_const_refs_in_expr(&q.return_value, ctx, &mut refs);
    }
    for action in &inv.actions {
        collect_entity_const_refs_in_steps(&action.body, ctx, &mut refs);
    }
    refs
}

/// Every `(entity, const)` pair referenced from any entity, test, fuzz or
/// invariant. Test harnesses import the combined project file, so each
/// `__cam_const_*` library must be declared there exactly once (solc 2333).
pub fn collect_program_foreign_const_refs(
    program: &Program,
    ctx: &EvmCtx,
) -> HashSet<(String, String)> {
    let mut refs = HashSet::new();
    for entity in &program.entities {
        refs.extend(collect_foreign_const_refs_in_entity(entity, ctx));
    }
    for t in &program.tests {
        collect_entity_const_refs_in_steps(&t.body, ctx, &mut refs);
    }
    for f in &program.fuzz_tests {
        collect_entity_const_refs_in_steps(&f.body, ctx, &mut refs);
    }
    for inv in &program.invariants {
        refs.extend(collect_entity_const_refs_for_invariant(inv, ctx));
    }
    refs
}

pub fn emit_foreign_const_libraries(
    program: &Program,
    typed: &crate::ir::checked::TypedProgram,
    refs: &HashSet<(String, String)>,
    ctx: &EvmCtx,
    scratch: &RefCell<EmitScratch>,
    out: &mut String,
) {
    if refs.is_empty() {
        return;
    }
    let mut by_entity: HashMap<String, HashSet<String>> = HashMap::new();
    for (ent, cname) in refs {
        by_entity.entry(ent.clone()).or_default().insert(cname.clone());
    }
    let mut entities: Vec<_> = by_entity.keys().cloned().collect();
    entities.sort();
    for ent_name in entities {
        let consts = &by_entity[&ent_name];
        let entity = program
            .entities
            .iter()
            .find(|e| e.name == ent_name)
            .unwrap_or_else(|| panic!("foreign const entity '{}' not in program", ent_name));
        out.push_str(&format!("library {} {{\n", foreign_const_library_name(&ent_name)));
        let mut names: Vec<_> = consts.iter().cloned().collect();
        names.sort();
        for cname in names {
            let c = entity
                .constants
                .iter()
                .find(|c| c.name == cname)
                .unwrap_or_else(|| panic!("const '{}' missing on entity '{}'", cname, ent_name));
            let ty = sol_type_entity(entity, &c.ty, true, ctx);
            let val = super::entity::closed_constant(
                typed,
                crate::ir::ty::DeclarationScope::Entity(ent_name.clone()),
                &c.name,
                ctx,
                scratch,
            );
            out.push_str(&format!(
                "    {} internal constant {} = {};\n",
                ty, cname, val
            ));
        }
        out.push_str("}\n\n");
    }
}
