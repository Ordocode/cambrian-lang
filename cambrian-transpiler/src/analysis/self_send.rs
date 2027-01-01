// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! Same-entity route reachability on the AST: which private routes a
//! same-entity send targets (they need a self-call wrapper on EVM), and
//! whether any route of an entity calls a given route.

use std::collections::{BTreeSet, HashMap as StdHashMap};

use crate::analysis::{classify_message_dest, SendTarget};
use crate::ast::{Entity, Expr, Program, Route, RouteAction, RouteBody};

/// Private routes targeted by same-entity typed `Send` / `VarCall` need a
/// thin `external` wrapper so `this._camSelf_*()` performs a Solidity-style
/// self-call (`msg.sender == address(this)` in the callee).
fn collect_private_self_send_actions(
    actions: &[RouteAction],
    entity: &Entity,
    route: &Route,
    program: &Program,
    let_env: &StdHashMap<String, Expr>,
    out: &mut BTreeSet<String>,
) {
    for action in actions {
        match action {
            RouteAction::Send {
                message: Some(msg),
                dest,
                ..
            }
            | RouteAction::VarCall {
                message: msg,
                dest,
                ..
            } => {
                // A value typed `Address<Self>` may be this instance too; the
                // printer checks `dest == address(this)` before the self-call.
                let same = match classify_message_dest(dest, msg, entity, route, program, let_env) {
                    SendTarget::SameEntity { .. } => true,
                    SendTarget::DynamicTyped { entity: e, .. } => e == entity.name,
                    _ => false,
                };
                if same {
                    if let Some(tr) = entity.routes.iter().find(|r| r.name == *msg) {
                        if tr.is_private {
                            out.insert(msg.clone());
                        }
                    }
                }
            }
            RouteAction::Conditional {
                then_actions,
                else_actions,
                ..
            } => {
                collect_private_self_send_actions(
                    then_actions,
                    entity,
                    route,
                    program,
                    let_env,
                    out,
                );
                collect_private_self_send_actions(
                    else_actions,
                    entity,
                    route,
                    program,
                    let_env,
                    out,
                );
            }
            RouteAction::For { body, .. } => {
                collect_private_self_send_actions(body, entity, route, program, let_env, out);
            }
            RouteAction::OnRevert { action, .. } => collect_private_self_send_actions(
                std::slice::from_ref(action.as_ref()),
                entity,
                route,
                program,
                let_env,
                out,
            ),
            RouteAction::Rescue { action, .. } => collect_private_self_send_actions(
                std::slice::from_ref(action.as_ref()),
                entity,
                route,
                program,
                let_env,
                out,
            ),
            _ => {}
        }
    }
}

pub(crate) fn collect_private_self_send_routes(
    entity: &Entity,
    program: &Program,
) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for route in &entity.routes {
        let empty = StdHashMap::new();
        match &route.body {
            RouteBody::Unphased(actions) => {
                collect_private_self_send_actions(actions, entity, route, program, &empty, &mut out);
            }
            RouteBody::Phased(phases) => {
                for phase in phases {
                    collect_private_self_send_actions(
                        &phase.actions,
                        entity,
                        route,
                        program,
                        &empty,
                        &mut out,
                    );
                }
            }
            RouteBody::Mixed(phases, trailing) => {
                for phase in phases {
                    collect_private_self_send_actions(
                        &phase.actions,
                        entity,
                        route,
                        program,
                        &empty,
                        &mut out,
                    );
                }
                collect_private_self_send_actions(trailing, entity, route, program, &empty, &mut out);
            }
        }
    }
    out
}

pub(crate) fn entity_calls_route(entity: &Entity, target: &str) -> bool {
    let mut found = false;
    for r in &entity.routes {
        for action in r.body.all_actions() {
            crate::analysis::walk::for_each_action(action, &mut |a| {
                if let RouteAction::CallRoute { name, .. } = a {
                    if name == target {
                        found = true;
                    }
                }
            });
        }
    }
    found
}
