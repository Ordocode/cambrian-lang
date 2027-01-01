// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! Spec-step lint helpers (`test` / `property` / `fuzz` bodies).
//!
//! Off the EVM domain, `call constructor()` immediately followed by
//! `msg { sender: … }` runs the init route under the prior `MsgCtx`; validator
//! **W11** warns on it. On the EVM domain the order is the reverse (the first
//! init call is the factory deploy, **V81**); see `docs/LANGUAGE.md`.

use crate::ast::{Entity, TestStep};

/// True when `route` names this entity's init / constructor route.
pub fn is_init_route_call(entity: &Entity, route: &str) -> bool {
    if route == "constructor" {
        return entity
            .routes
            .iter()
            .any(|r| r.is_init || r.name == "constructor");
    }
    entity
        .routes
        .iter()
        .any(|r| r.name == route && (r.is_init || r.name == "constructor"))
}

/// True when `steps` contain `call <init-route>` immediately followed by
/// `msg { sender: … }` (the pattern warned by **W11**).
pub fn has_ctor_before_msg_pattern(entity: &Entity, steps: &[TestStep]) -> bool {
    let mut i = 0;
    while i + 1 < steps.len() {
        if let TestStep::Call { route, .. } = &steps[i] {
            if is_init_route_call(entity, route) {
                if let TestStep::SetContext { namespace, fields } = &steps[i + 1] {
                    if namespace == "msg"
                        && fields.iter().any(|(name, _)| name == "sender")
                    {
                        return true;
                    }
                }
            }
        }
        i += 1;
    }
    false
}
