// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! `^member` in route actions. EVM and Lean read it as the committed state (C28);
//! Acki Nacki keeps it out of actions (V79, C39), and the predictable profile
//! refuses it until P10 (L20, C41).

use super::super::registry::ValidateCtx;
use super::super::{entity, Diagnostic};

pub fn run_v79(ctx: &ValidateCtx<'_>, diags: &mut Vec<Diagnostic>) {
    for e in &ctx.program.entities {
        entity::check_temporal_ref_in_actions(
            e,
            "V79",
            "is not allowed in a route action on this target",
            diags,
        );
    }
}

pub fn run_l20(ctx: &ValidateCtx<'_>, diags: &mut Vec<Diagnostic>) {
    if !ctx.lean.predictable {
        return;
    }
    for e in &ctx.program.entities {
        entity::check_temporal_ref_in_actions(
            e,
            "L20",
            "is not allowed in a route action in the predictable profile",
            diags,
        );
    }
}
