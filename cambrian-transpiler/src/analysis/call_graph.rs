// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! Same-entity and cross-entity call/send edge extraction.

use std::collections::BTreeSet;

use crate::ast::{Entity, Program, Route, RouteAction};

use super::send_target::{classify_dest, SendTarget};
use super::walk::for_each_route_action;

/// Names of same-entity routes that `route` invokes synchronously —
/// via `call name(...)`, or a typed self `~>` / `var … ~>` send whose
/// destination resolves to `<Self>.address(...)`, or a same-entity deployment.
pub fn same_entity_callees(
    program: &Program,
    entity: &Entity,
    route: &Route,
) -> Vec<String> {
    same_entity_callees_with(program, entity, route, true)
}

/// [`same_entity_callees`] with deployment edges optional: the Lean
/// predictable profile lowers `deploy` without invoking the constructor.
pub fn same_entity_callees_with(
    program: &Program,
    entity: &Entity,
    route: &Route,
    deploy_edges: bool,
) -> Vec<String> {
    let mut deps: BTreeSet<String> = BTreeSet::new();
    for_each_route_action(&route.body, |action| match action {
        RouteAction::Deploy { entity: target, .. } if deploy_edges && target == &entity.name => {
            if let Some(init) = entity.routes.iter().find(|r| crate::ast::is_init_route(r)) {
                deps.insert(init.name.clone());
            }
        }
        RouteAction::CallRoute { name, .. } => {
            if entity.routes.iter().any(|r| r.name == *name) {
                deps.insert(name.clone());
            }
        }
        RouteAction::Send {
            message: Some(msg),
            dest,
            ..
        }
        | RouteAction::VarCall {
            message: msg, dest, ..
        } => {
            if let SendTarget::SameEntity { .. } = classify_dest(dest, entity, route, program)
            {
                if entity.routes.iter().any(|r| r.name == *msg) {
                    deps.insert(msg.clone());
                }
            }
        }
        _ => {}
    });
    deps.into_iter().collect()
}

/// Other in-program entities whose routes this entity's routes call
/// directly (typed cross-entity `~>` / `var … ~>` or deployment). Includes
/// `DynamicTyped` dispatch targets since those still need `Other.Routes.*`
/// in scope for Lean.
pub fn cross_entity_route_dependencies(program: &Program, entity: &Entity) -> Vec<String> {
    cross_entity_route_dependencies_with(program, entity, true)
}

/// [`cross_entity_route_dependencies`] with deployment edges optional.
pub fn cross_entity_route_dependencies_with(
    program: &Program,
    entity: &Entity,
    deploy_edges: bool,
) -> Vec<String> {
    let mut deps = BTreeSet::new();
    for route in &entity.routes {
        for_each_route_action(&route.body, |action| {
            if let Some(ent) = cross_entity_target(action, entity, route, program, deploy_edges) {
                deps.insert(ent);
            }
        });
    }
    deps.into_iter().collect()
}

pub(super) fn cross_entity_target(
    action: &RouteAction,
    self_entity: &Entity,
    route: &Route,
    program: &Program,
    deploy_edges: bool,
) -> Option<String> {
    if let RouteAction::Deploy { entity, .. } = action {
        if !deploy_edges {
            return None;
        }
        return program.entities.iter()
            .find(|e| e.name == *entity && e.name != self_entity.name
                && e.routes.iter().any(crate::ast::is_init_route))
            .map(|e| e.name.clone());
    }
    let dest = match action {
        RouteAction::Send { dest, .. } | RouteAction::VarCall { dest, .. } => dest,
        _ => return None,
    };
    match classify_dest(dest, self_entity, route, program) {
        SendTarget::CrossEntity { entity, .. } | SendTarget::DynamicTyped { entity, .. } => {
            Some(entity)
        }
        _ => None,
    }
}
