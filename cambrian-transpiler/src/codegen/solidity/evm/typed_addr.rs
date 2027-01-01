// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! EVM codegen — typed-address collectors: the entities a route reaches through
//! typed addresses, for the interface declarations a contract needs.

use crate::ast::{Entity, Expr, ExprKind, Route, RouteAction};
use crate::codegen::types::resolve_target_entity;

pub(crate) fn collect_typed_addr_refs_from_action(
    action: &RouteAction,
    entity: &Entity,
    route: &Route,
    defined: &[&str],
    ext: &mut Vec<String>,
    int: &mut Vec<String>,
) {
    match action {
        RouteAction::Let { value, .. } => {
            collect_typed_addr_refs_from_expr(value, entity, route, defined, ext, int);
        }
        RouteAction::Send { dest, .. } => {
            if let Some(en) = resolve_target_entity(dest, entity, route) {
                if defined.contains(&en.as_str()) {
                    if !int.contains(&en) {
                        int.push(en);
                    }
                } else if !ext.contains(&en) {
                    ext.push(en);
                }
            }
        }
        RouteAction::Conditional {
            then_actions,
            else_actions,
            ..
        } => {
            for a in then_actions {
                collect_typed_addr_refs_from_action(a, entity, route, defined, ext, int);
            }
            for a in else_actions {
                collect_typed_addr_refs_from_action(a, entity, route, defined, ext, int);
            }
        }
        RouteAction::VarCall { dest, .. } => {
            if let Some(en) = resolve_target_entity(dest, entity, route) {
                if defined.contains(&en.as_str()) {
                    if !int.contains(&en) {
                        int.push(en);
                    }
                } else if !ext.contains(&en) {
                    ext.push(en);
                }
            }
        }
        RouteAction::OnRevert { action, throw } => {
            collect_typed_addr_refs_from_action(action, entity, route, defined, ext, int);
            collect_typed_addr_refs_from_action(throw, entity, route, defined, ext, int);
        }
        RouteAction::Rescue { action, .. } => {
            collect_typed_addr_refs_from_action(action, entity, route, defined, ext, int);
        }
        RouteAction::For { body, iter, .. } => {
            collect_typed_addr_refs_from_expr(iter, entity, route, defined, ext, int);
            for a in body {
                collect_typed_addr_refs_from_action(a, entity, route, defined, ext, int);
            }
        }
        _ => {}
    }
}

pub(crate) fn collect_typed_addr_refs_from_expr(
    expr: &Expr,
    entity: &Entity,
    route: &Route,
    defined: &[&str],
    ext: &mut Vec<String>,
    int: &mut Vec<String>,
) {
    if let ExprKind::MethodCall(base, _, _) = &expr.kind {
        if let Some(en) = resolve_target_entity(base, entity, route) {
            if defined.contains(&en.as_str()) {
                if !int.contains(&en) {
                    int.push(en);
                }
            } else if !ext.contains(&en) {
                ext.push(en);
            }
        }
    }
}
