// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! V78 (C38): outside member transforms a storage map is never a value. Bound to
//! the EVM domain (EVM and Lean); Acki Nacki keeps its value semantics (C24).

use super::super::registry::ValidateCtx;
use super::super::{entity, Diagnostic};
use super::family_runners;

#[allow(dead_code)]
pub const CODES: &[&str] = &["V78"];

fn collect(ctx: &ValidateCtx<'_>, diags: &mut Vec<Diagnostic>) {
    entity::check_map_values(ctx.program, diags);
}

family_runners! {
    "map_values", collect,
    run_v78 => "V78",
}
