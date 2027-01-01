// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! Lean codegen — send queries: whether an entity's routes call an extern
//! entity, and which route takes a native value transfer. The send lowering
//! itself is in the checked route printer ([`super::super::checked`]).

use std::collections::HashMap;

use crate::ast::{Entity, Expr, Pattern, Program, Route, RouteAction, RouteBody};


// Re-exports for adapter-internal call sites (P2 Step A).
pub(crate) use crate::analysis::{classify_dest, SendTarget};

// ---------------------------------------------------------------------------
// Detection
// ---------------------------------------------------------------------------

/// True when any route on `entity` contains a typed send / var-call
/// whose destination resolves to an `extern entity` route (lowered via
/// the `Cambrian.Generated.Extern` axioms). Used to decide whether the
/// entity's `Routes` module must `import Cambrian.Generated.Extern`.
pub(crate) fn route_set_calls_extern(program: &Program, entity: &Entity) -> bool {
    for route in &entity.routes {
        let empty = HashMap::new();
        let found = match &route.body {
            RouteBody::Unphased(actions) => {
                actions_call_extern(actions, program, entity, route, &empty)
            }
            RouteBody::Phased(phases) => phases
                .iter()
                .any(|phase| actions_call_extern(&phase.actions, program, entity, route, &empty)),
            RouteBody::Mixed(phases, trailing) => {
                phases.iter().any(|phase| {
                    actions_call_extern(&phase.actions, program, entity, route, &empty)
                }) || actions_call_extern(trailing, program, entity, route, &empty)
            }
        };
        if found {
            return true;
        }
    }
    false
}

fn actions_call_extern(
    actions: &[RouteAction],
    program: &Program,
    entity: &Entity,
    route: &Route,
    outer_let_env: &HashMap<String, Expr>,
) -> bool {
    let mut let_env = outer_let_env.clone();
    for action in actions {
        let calls_extern = match action {
            RouteAction::Send {
                message: Some(message),
                dest,
                ..
            }
            | RouteAction::VarCall { message, dest, .. } => matches!(
                crate::analysis::classify_message_dest(
                    dest, message, entity, route, program, &let_env,
                ),
                SendTarget::ExternEntity { .. }
            ),
            RouteAction::Conditional {
                then_actions,
                else_actions,
                ..
            } => {
                actions_call_extern(then_actions, program, entity, route, &let_env)
                    || actions_call_extern(else_actions, program, entity, route, &let_env)
            }
            RouteAction::For { body, .. } => {
                actions_call_extern(body, program, entity, route, &let_env)
            }
            RouteAction::OnRevert { action, .. } => actions_call_extern(
                std::slice::from_ref(action.as_ref()),
                program,
                entity,
                route,
                &let_env,
            ),
            RouteAction::Rescue { action, .. } => actions_call_extern(
                std::slice::from_ref(action.as_ref()),
                program,
                entity,
                route,
                &let_env,
            ),
            _ => false,
        };
        if calls_extern {
            return true;
        }
        if let RouteAction::Let {
            pattern: Pattern::Ident(name),
            value,
        } = action
        {
            let_env.insert(name.clone(), value.clone());
        }
    }
    false
}

// ---------------------------------------------------------------------------
// Target classification — owned by `crate::analysis::send_target` (P2).
// ---------------------------------------------------------------------------

/// EVM `payable` surface: `accept`, `receive`, or any route that reads
/// `msg::value`; never `view` / `pure` (T-ARCH-013 / W2-BC-07b).
pub(crate) fn route_accepts_native_value(route: &Route, entity: &Entity) -> bool {
    crate::analysis::route_accepts_native_value(route, entity)
}

// ---------------------------------------------------------------------------
// Lowering — raw value transfer
// ---------------------------------------------------------------------------

// ---------------------------------------------------------------------------
// Lowering — typed self-call (var-capture form)
// ---------------------------------------------------------------------------

/// `receive` preferred over `fallback` for plain value transfers (EVM P0-E).
pub(crate) fn resolve_payable_entry_route(entity: &Entity) -> Option<&Route> {
    entity
        .routes
        .iter()
        .find(|r| r.name == "receive")
        .or_else(|| entity.routes.iter().find(|r| r.name == "fallback"))
}

