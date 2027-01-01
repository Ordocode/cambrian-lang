// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! T43 (EVM domain): a `msg { .. }` / `sys { .. }` step in a `test` / `fuzz` /
//! `property` body names a field the harness cannot set. Such a pin used to
//! become a comment, so the test ran without it.

use super::super::registry::ValidateCtx;
use super::super::Diagnostic;
use super::factory_deploy::spec_bodies;
use crate::ast::TestStep;

/// The fields a spec step may set on the EVM domain, with their aliases.
pub(crate) fn settable_context_field(namespace: &str, field: &str) -> bool {
    match namespace {
        "msg" => matches!(field, "sender" | "value" | "timestamp"),
        "sys" => matches!(
            field,
            "now"
                | "timestamp"
                | "balance"
                | "origin"
                | "block_number"
                | "blockNumber"
                | "number"
                | "logicaltime"
                | "chainid"
                | "chainId"
                | "chain_id"
        ),
        _ => false,
    }
}

pub fn run_t43(ctx: &ValidateCtx<'_>, diags: &mut Vec<Diagnostic>) {
    for (label, _, body) in spec_bodies(ctx) {
        for step in body {
            let TestStep::SetContext { namespace, fields } = step else { continue };
            for (field, _) in fields {
                if !settable_context_field(namespace, field) {
                    diags.push(Diagnostic::error(
                        "T43",
                        format!(
                            "{label}: `{namespace} {{ {field}: … }}` is not a context field a test can set \
                             (msg: sender, value, timestamp; sys: now / timestamp, balance, origin, \
                             block_number / blockNumber / number / logicaltime, chainid / chainId / chain_id)"
                        ),
                    ));
                }
            }
        }
    }
}
