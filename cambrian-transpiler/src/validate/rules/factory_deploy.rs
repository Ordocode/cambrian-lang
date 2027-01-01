// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! Spec-body sender around the subject's first init call.
//!
//! V81 (EVM domain, deterministic, outside the Lean predictable profile): an
//! unqualified init call before the subject is deployed (the first, and each
//! after a deploy expected to throw) goes through `CambrianFactory.deploy*`
//! with the sender in force as its caller. The factory admits only its owner
//! (the test contract), so a `msg { sender: X }` before that call makes it
//! fail with `FactoryUnauthorized` before the init route runs. Only a call that
//! expects exactly that throw may follow a sender.
//!
//! W11 (other domains): there the init route runs under the message context in
//! force, so a sender set right after the init call is too late for it.

use super::super::registry::ValidateCtx;
use super::super::warnings;
use super::super::Diagnostic;
use crate::ast::{Entity, ExpectThrowRef, TestStep};
use crate::platform_throw::{code_for_platform_name, post_call_assertions, FACTORY_UNAUTHORIZED};
use crate::spec_normalize::is_init_route_call;

/// Spec bodies with their label and subject entity.
pub(super) fn spec_bodies<'a>(ctx: &'a ValidateCtx<'_>) -> Vec<(String, &'a Entity, &'a [TestStep])> {
    let p = ctx.program;
    let find = |name: &str| p.entities.iter().find(|e| e.name == name);
    let mut out = Vec::new();
    for t in &p.tests {
        if let Some(e) = find(&t.entity_name) {
            out.push((format!("test \"{}\"", t.name), e, t.body.as_slice()));
        }
    }
    for f in &p.fuzz_tests {
        if let Some(e) = find(&f.entity_name) {
            out.push((format!("fuzz \"{}\"", f.name), e, f.body.as_slice()));
        }
    }
    for pr in &p.properties {
        if let Some(e) = find(&pr.entity_name) {
            out.push((format!("property \"{}\"", pr.name), e, pr.body.as_slice()));
        }
    }
    out
}

/// The route of the first unqualified init call that deploys the subject
/// through the factory while a `msg { sender }` is in force, unless it
/// expects `FactoryUnauthorized`. Every init call deploys until one is not
/// expected to throw (a failed deploy leaves the subject undeployed); a
/// `deploy` of the subject first ends the search: later init calls target
/// that instance.
pub(crate) fn sender_before_first_init(entity: &Entity, steps: &[TestStep]) -> Option<String> {
    let mut sender = false;
    for (i, step) in steps.iter().enumerate() {
        match step {
            TestStep::SetContext { namespace, fields } if namespace == "msg" => {
                sender |= fields.iter().any(|(k, _)| k == "sender");
            }
            TestStep::Call { target: None, route, .. } if is_init_route_call(entity, route) => {
                let mut expects_throw = false;
                let mut expects_refusal = false;
                for s in post_call_assertions(&steps[i + 1..]) {
                    if let TestStep::ExpectThrow { target } = s {
                        expects_throw = true;
                        expects_refusal |= matches!(target, ExpectThrowRef::Platform(n)
                            if code_for_platform_name(n) == Some(FACTORY_UNAUTHORIZED));
                    }
                }
                if sender && !expects_refusal {
                    return Some(route.clone());
                }
                if !expects_throw {
                    return None;
                }
            }
            TestStep::DeployPeer { entity: e, .. } if e == &entity.name => return None,
            _ => {}
        }
    }
    None
}

pub fn run_v81(ctx: &ValidateCtx<'_>, diags: &mut Vec<Diagnostic>) {
    if !ctx.deterministic || ctx.lean.predictable {
        return;
    }
    for (label, entity, body) in spec_bodies(ctx) {
        if let Some(route) = sender_before_first_init(entity, body) {
            diags.push(Diagnostic::error(
                "V81",
                format!(
                    "{label}: `msg {{ sender: … }}` is in force for `call {route}(…)` of '{}' before the subject is deployed. \
                     That call deploys the subject through `CambrianFactory.deploy*` with this sender as \
                     its caller, which the factory refuses (`platform::FactoryUnauthorized`) before \
                     '{route}' runs. Write `msg {{ sender: … }}` after the first successful `call {route}(…)` \
                     (the init route cannot read `msg::sender`, V62; pass the account as an argument), \
                     or expect `throw platform::FactoryUnauthorized` on that call.",
                    entity.name
                ),
            ));
        }
    }
}

pub fn run_w11(ctx: &ValidateCtx<'_>, diags: &mut Vec<Diagnostic>) {
    for (label, entity, body) in spec_bodies(ctx) {
        if label.starts_with("fuzz ") {
            continue;
        }
        warnings::lint_ctor_before_msg(&label, entity, body, diags);
    }
}
