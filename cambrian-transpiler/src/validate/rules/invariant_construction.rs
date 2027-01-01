// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! Explicit invariant construction is a closed, typed input to setup, not a state pin.
use crate::ast::{Expr, ExprKind, Type};
use super::super::{registry::ValidateCtx, Diagnostic};

fn needs_ambient_setup(expr: &Expr) -> bool {
    if matches!(&expr.kind, ExprKind::MsgField(_) | ExprKind::SysField(_) | ExprKind::FnCall(_, _)
        | ExprKind::NamespacedCall { .. } | ExprKind::MacroRef(_, _) | ExprKind::AddressOf { .. }) {
        return true;
    }
    let mut found = false;
    crate::analysis::route_facts::walk_expr_children(expr, &mut |child| {
        found |= needs_ambient_setup(child);
    });
    found
}

fn literal_fits(expr: &Expr, ty: &Type) -> bool {
    let Type::Simple(name) = ty else { return false; };
    if name == "bool" { return matches!(&expr.kind, ExprKind::BoolLiteral(_)); }
    let bits = match name.as_str() {
        "address" => 160,
        "U256" | "u256" | "uint256" => 256,
        _ => match name.strip_prefix("uint").or_else(|| name.strip_prefix('u'))
            .and_then(|n| n.parse::<u32>().ok()) {
            Some(n @ (8 | 16 | 32 | 64 | 128)) => n,
            _ => return false,
        },
    };
    let ExprKind::IntLiteral(v) = &expr.kind else { return false; };
    match bits {
        256 => true,
        129..=255 => v.hi < (1u128 << (bits - 128)),
        128 => v.hi == 0,
        _ => v.hi == 0 && v.lo < (1u128 << bits),
    }
}

pub fn validate(ctx: &ValidateCtx<'_>, diags: &mut Vec<Diagnostic>) {
    for inv in &ctx.program.invariants {
        if inv.constructions.is_empty() { continue; }
        let mut reject = |message: &str| diags.push(Diagnostic::error(
            "I19", format!("invariant {:?}: {message}", inv.name)));
        if inv.constructions.len() != 1 {
            reject("exactly one construct clause is allowed");
            continue;
        }
        if !inv.is_single_entity() {
            reject("explicit construction currently requires a single entity");
            continue;
        }
        let Some(entity) = ctx.program.entities.iter().find(|e| e.name == inv.entity_name()) else { continue; };
        if entity.members.iter().any(|m| m.is_identity) {
            reject("explicit construction with identity seeds is not supported yet");
        }
        if inv.instances.iter().any(|i| i.init_specified || !i.init.is_empty() || !i.forall_state.is_empty()) {
            reject("construct cannot be combined with init pins or forall state");
        }
        if inv.deploy.len() != 1 || !literal_fits(&inv.deploy[0], &Type::Simple("address".into())) {
            reject("construct requires one closed address literal in deploy { ... }");
        }
        if inv.context.entries.iter().any(|e| e.namespace == "msg" && e.field == "sender") {
            reject("construct uses deploy for setup sender; use senders for actions, not ctx.msg::sender");
        }
        let Some(route) = entity.routes.iter().find(|r| crate::ast::is_init_route(r)) else {
            reject("construct requires an existing constructor/init route");
            continue;
        };
        let args = &inv.constructions[0];
        // Factory initialize's caller is not the legacy deploy pin. Until shared
        // context modeling exists, explicit setup cannot depend on that context.
        if !route.body.is_empty() || !route.from_clauses.is_empty()
            || route.where_clauses.iter().any(|w| needs_ambient_setup(&w.condition)
                || w.error_args.iter().any(needs_ambient_setup))
            || entity.constants.iter().any(|c| needs_ambient_setup(&c.value))
            || entity.members.iter().any(|m| m.default_value.as_ref().is_some_and(needs_ambient_setup)
                || m.transforms.iter().filter(|t| t.route_name == route.name).any(|t| needs_ambient_setup(&t.body))) {
            reject("explicit construction currently requires parameter/state-only setup: no context reads, helper calls, from clauses or route-body actions");
        }
        if args.len() != route.params.len() {
            reject("construct argument count must exactly match the constructor");
            continue;
        }
        for (arg, param) in args.iter().zip(&route.params) {
            if !literal_fits(arg, &param.ty) {
                reject(&format!("construct argument '{}' requires a closed bool/address/unsigned integer literal within its declared type {:?}", param.name, param.ty));
            }
        }
    }
}

pub fn unsupported_target(ctx: &ValidateCtx<'_>, diags: &mut Vec<Diagnostic>) {
    for inv in &ctx.program.invariants {
        if !inv.constructions.is_empty() {
            diags.push(Diagnostic::error("I20", format!(
                "invariant {:?}: explicit construct is supported only in the EVM domain (EVM and Lean)", inv.name)));
        }
    }
}
