// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! V34–V35: `emit` against declared events (universal kernel semantics).
//!
//! V36 (≤3 `indexed` params) is an EVM ABI-log limit and lives in
//! `evm_domain.rs` with a `Domains([Evm])` binding.

use super::super::registry::ValidateCtx;
use super::super::{check_events, Diagnostic};
use super::family_runners;

#[allow(dead_code)]
pub const CODES: &[&str] = &["V34", "V35"];

pub fn collect(ctx: &ValidateCtx<'_>, diags: &mut Vec<Diagnostic>) {
    check_events(ctx.program, diags);
    super::super::test_checks::check_expect_emits(ctx.program, diags);
}

family_runners! {
    "events", collect,
    run_v34 => "V34",
    run_v35 => "V35",
}

/// T45: an `expect throw` / `expect panic` belongs to the `call` or `deploy`
/// before it, with only that step's other `expect`s between them. After any
/// other step Foundry has already let the call revert, and Lean ended the
/// statement at the failure and lost the rest of the body.
pub fn run_t45(ctx: &ValidateCtx<'_>, diags: &mut Vec<Diagnostic>) {
    use crate::ast::TestStep;
    for (label, _, body) in super::factory_deploy::spec_bodies(ctx) {
        // The step that separates the last call from the current one.
        let mut gap: Option<String> = None;
        let mut called = false;
        for step in body {
            let other = match step {
                TestStep::Call { .. } | TestStep::DeployPeer { .. } => {
                    called = true;
                    gap = None;
                    continue;
                }
                TestStep::ExpectThrow { .. } => {
                    if let (true, Some(step)) = (called, &gap) {
                        diags.push(Diagnostic::error(
                            "T45",
                            format!(
                                "{label}: `{step}` stands between a call and its `expect throw`; write the \
                                 `expect throw` right after the call, and move `{step}` before the call or after the \
                                 `expect throw`"
                            ),
                        ));
                    }
                    continue;
                }
                TestStep::ExpectState { .. }
                | TestStep::ExpectReturn { .. }
                | TestStep::ExpectReturnTuple { .. }
                | TestStep::ExpectReturnLens { .. }
                | TestStep::ExpectPred { .. }
                | TestStep::ExpectEffects { .. } => continue,
                TestStep::Let { name, .. } => format!("let {name}"),
                TestStep::SetContext { namespace, .. } => format!("{namespace} {{ .. }}"),
                TestStep::ExpectEmit { event_name, .. } => format!("expect emit {event_name}"),
                TestStep::SetRegistry { entity_name, .. } => format!("registry {entity_name}"),
                TestStep::Assume { .. } => "assume".to_owned(),
                TestStep::Bound { var, .. } => format!("bound {var}"),
                TestStep::SkipIf { .. } => "skip if".to_owned(),
                TestStep::AdvanceTime { .. } => "advanceTime".to_owned(),
            };
            gap.get_or_insert(other);
        }
    }
}

/// T44: an `expect emit` belongs to the `call` after it (Foundry's
/// `expectEmit`). Without one it has nothing to match: Foundry fails the test
/// and Lean had no call to attach it to. A `deploy` before that call would be
/// the call Foundry checks, while Lean attaches the expectation to the later
/// `call`, so it is refused too.
pub fn run_t44(ctx: &ValidateCtx<'_>, diags: &mut Vec<Diagnostic>) {
    use crate::ast::TestStep;
    for (label, _, body) in super::factory_deploy::spec_bodies(ctx) {
        let mut pending: Option<&str> = None;
        for step in body {
            match step {
                TestStep::ExpectEmit { event_name, .. } => {
                    pending.get_or_insert(event_name.as_str());
                }
                TestStep::Call { .. } => pending = None,
                TestStep::DeployPeer { binding, .. } => {
                    if let Some(event) = pending.take() {
                        diags.push(Diagnostic::error(
                            "T44",
                            format!(
                                "{label}: `expect emit {event}` is followed by `deploy {binding}` before a `call`; \
                                 the `call` whose events it checks must come first"
                            ),
                        ));
                    }
                }
                _ => {}
            }
        }
        if let Some(event) = pending {
            diags.push(Diagnostic::error(
                "T44",
                format!(
                    "{label}: `expect emit {event}` is not followed by a `call`; an `expect emit` checks \
                     the events of the next call, and with none it cannot hold"
                ),
            ));
        }
    }
}
