// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! I17: the Foundry harness cannot run this invariant `check`.
//!
//! Bound to [`Language::Solidity`]: the Foundry harness only. A check runs in
//! the invariant test contract through the checked harness frame, or — when
//! it reads storage no getter returns, such as a whole member map — inside
//! its entity, in the test-only `<E>_CamHarness` subclass (P11b-6f). A check
//! neither can print is I17, with both reasons; the decision is the checked
//! IR's, the same one codegen makes.

use crate::codegen::solidity::core::checked::{entity_check_instance, spec_printable, INNER_MAP_KEYS};
use crate::codegen::solidity::evm::route::route_is_evm_read_only;
use crate::ir::checked::{Callee, TExpr, TExprKind};

use super::super::registry::ValidateCtx;
use super::super::Diagnostic;

#[allow(dead_code)]
pub const CODES: &[&str] = &["I17"];

pub fn run(ctx: &ValidateCtx<'_>, diags: &mut Vec<Diagnostic>) {
    if ctx.program.invariants.is_empty() {
        return;
    }
    let specs = crate::ir::checked::check_specs(ctx.program, crate::target::Domain::Evm);
    let evm = crate::codegen::solidity::EvmCtx::build(ctx.program, ctx.deterministic, true);
    for inv in &ctx.program.invariants {
        for (idx, check) in inv.checks.iter().enumerate() {
            let Some(e) = specs.specs.iter().find_map(|s| s.exprs.get(&check.id)) else { continue };
            if let Some((instance, route)) = state_changing_route(ctx.program, inv, e) {
                let d = Diagnostic::error(
                    "I17",
                    format!(
                        "invariant \"{}\": check #{idx} calls `{instance}{route}()`, which changes state; \
                         the Foundry check is a `view` function and can only call read-only routes",
                        inv.name
                    ),
                );
                diags.push(match check.id.span() {
                    Some(span) => d.with_span(span),
                    None => d,
                });
                continue;
            }
            let Err(frame) = spec_printable(e) else { continue };
            let Err(entity) = entity_check_instance(e, &evm) else { continue };
            // A `view` route is refused such a read as well (X01).
            let why = if entity == INNER_MAP_KEYS {
                entity.to_string()
            } else {
                format!(
                    "the test contract cannot print it ({frame}), and it cannot run inside its entity ({entity}). \
                     Rewrite the check as a `view` route if you cannot express it yet"
                )
            };
            let d = Diagnostic::error(
                "I17",
                format!("invariant \"{}\": check #{idx} has no Solidity lowering: {why}", inv.name),
            );
            diags.push(match check.id.span() {
                Some(span) => d.with_span(span),
                None => d,
            });
        }
    }
}

/// A route called in a check whose Solidity function is neither `view` nor
/// `pure`: the `instance.` prefix (empty for the subject) and the route.
fn state_changing_route(
    program: &crate::ast::Program,
    inv: &crate::ast::InvariantDecl,
    e: &TExpr,
) -> Option<(String, String)> {
    let mut found = None;
    e.any(&mut |n| {
        let TExprKind::Call(Callee::Route { instance, route }, _) = &n.kind else { return false };
        let entity_name = match instance {
            Some(name) => inv.instances.iter().find(|i| i.name == *name).map(|i| &i.entity),
            None if inv.instances.len() == 1 => Some(&inv.instances[0].entity),
            None => None,
        };
        let Some(entity) = entity_name.and_then(|n| program.entities.iter().find(|e| e.name == *n)) else {
            return false;
        };
        let Some(r) = entity.routes.iter().find(|r| r.name == *route) else { return false };
        if route_is_evm_read_only(r, entity) {
            return false;
        }
        let prefix = instance.as_ref().map(|i| format!("{i}.")).unwrap_or_default();
        found = Some((prefix, route.clone()));
        true
    });
    found
}
