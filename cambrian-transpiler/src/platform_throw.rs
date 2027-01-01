// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! Platform throw code table (90000+) — SSOT for validator V72/V74 and EVM harness lowering.

/// First reserved platform throw code (author `.cam` must not use numeric throws ≥ this).
pub const PLATFORM_THROW_MIN: u32 = 90_000;

/// EVM revert string for unauthorized factory `deploy*` (SMAFD U7 / Run #13).
pub const FACTORY_UNAUTHORIZED_THROW_MSG: &str = "throw(90001)";

pub const FACTORY_UNAUTHORIZED: u32 = 90_001;
pub const CREATE2_OCCUPIED: u32 = 90_002;
pub const INSUFFICIENT_BALANCE: u32 = 90_003;
pub const ALREADY_INITIALIZED: u32 = 90_004;
pub const NON_PAYABLE_VALUE: u32 = 90_005;
/// Lean only: a call outside the program whose `lean.external_calls` summary is
/// `unreachable` (P9-3); `Host.Respects` makes the host revert with it.
pub const HOST_UNREACHABLE: u32 = 90_006;

const PLATFORM_TABLE: &[(&str, u32)] = &[
    ("FactoryUnauthorized", FACTORY_UNAUTHORIZED),
    ("Create2Occupied", CREATE2_OCCUPIED),
    ("InsufficientBalance", INSUFFICIENT_BALANCE),
    ("AlreadyInitialized", ALREADY_INITIALIZED),
    ("NonPayableValue", NON_PAYABLE_VALUE),
];

/// Numeric author throw in the reserved platform range.
pub fn is_reserved_platform_code(code: u32) -> bool {
    code >= PLATFORM_THROW_MIN
}

/// Resolve a `platform::Name` to its numeric code.
pub fn code_for_platform_name(name: &str) -> Option<u32> {
    PLATFORM_TABLE
        .iter()
        .find(|(n, _)| *n == name)
        .map(|(_, c)| *c)
}

/// Known platform throw names for diagnostics / docs.
pub fn known_platform_names() -> impl Iterator<Item = &'static str> {
    PLATFORM_TABLE.iter().map(|(n, _)| *n)
}

/// Foundry `vm.expectRevert` payload for a numeric throw code.
pub fn throw_revert_message(code: u32) -> String {
    format!("throw({})", code)
}

/// Foundry `vm.expectRevert` payload for `expect throw platform::Name`.
pub fn platform_throw_revert_message(name: &str) -> Option<String> {
    code_for_platform_name(name).map(throw_revert_message)
}

/// The contiguous `expect *` steps that assert on the call before them.
pub(crate) fn post_call_assertions(following: &[crate::ast::TestStep]) -> impl Iterator<Item = &crate::ast::TestStep> {
    use crate::ast::TestStep;
    following.iter().take_while(|s| {
        matches!(
            s,
            TestStep::ExpectState { .. }
                | TestStep::ExpectThrow { .. }
                | TestStep::ExpectReturn { .. }
                | TestStep::ExpectReturnTuple { .. }
                | TestStep::ExpectReturnLens { .. }
                | TestStep::ExpectEffects { .. }
                | TestStep::ExpectPred { .. }
        )
    })
}

/// Whether a subject init call, followed by `following` steps, goes through
/// `CambrianFactory.deploy*` on Foundry. A re-init of an initialized subject
/// that expects `AlreadyInitialized` calls `initialize()` on the live
/// instance instead, which the factory admission does not gate.
pub fn init_call_through_factory(subject_initialized: bool, following: &[crate::ast::TestStep]) -> bool {
    use crate::ast::{ExpectThrowRef, TestStep};
    let expects_already_initialized = post_call_assertions(following).any(|s| match s {
        TestStep::ExpectThrow { target: ExpectThrowRef::Numeric(c) } => *c == ALREADY_INITIALIZED,
        TestStep::ExpectThrow { target: ExpectThrowRef::Platform(n) } => {
            code_for_platform_name(n) == Some(ALREADY_INITIALIZED)
        }
        _ => false,
    });
    !(subject_initialized && expects_already_initialized)
}

/// Whether the steps right after a call expect it to throw.
pub fn call_expects_throw(following: &[crate::ast::TestStep]) -> bool {
    post_call_assertions(following).any(|s| matches!(s, crate::ast::TestStep::ExpectThrow { .. }))
}

/// Whether the EVM rejects a non-zero value sent to `route` at entry
/// (`NonPayableValue`). A deploy has its own value policy.
pub fn entry_rejects_value(entity: &crate::ast::Entity, route: &crate::ast::Route) -> bool {
    !crate::ast::is_init_route(route) && !crate::analysis::route_facts::route_accepts_native_value(route, entity)
}

/// The value a `msg { .. }` step sets for the next call (the last one written).
pub fn set_value(fields: &[(String, crate::ast::Expr)]) -> Option<&crate::ast::Expr> {
    fields.iter().rev().find(|(name, _)| name == "value").map(|(_, v)| v)
}

/// Whether `expr` reads `msg::value`.
pub(crate) fn reads_value(expr: &crate::ast::Expr) -> bool {
    mentions(expr, &|kind| matches!(kind, crate::ast::ExprKind::MsgField(f) if f == "value"))
}

fn mentions(expr: &crate::ast::Expr, what: &dyn Fn(&crate::ast::ExprKind) -> bool) -> bool {
    let mut found = what(&expr.kind);
    crate::analysis::route_facts::walk_expr_children(expr, &mut |child| found |= mentions(child, what));
    found
}

fn takes_value(step: &crate::ast::TestStep) -> bool {
    matches!(step, crate::ast::TestStep::Call { .. } | crate::ast::TestStep::DeployPeer { .. })
}

fn step_sets_value(step: &crate::ast::TestStep) -> Option<&crate::ast::Expr> {
    match step {
        crate::ast::TestStep::SetContext { namespace, fields } if namespace == "msg" => set_value(fields),
        _ => None,
    }
}

/// What `msg::value` reads at a step of a spec body (the expectations of a
/// call read what that call sent and are not asked here).
pub(crate) enum PendingValue<'a> {
    /// No step decides it: the body's `ctx { msg::value }` pin, or 0.
    Start,
    /// The `msg { value }` step at this index.
    Set(usize, &'a crate::ast::Expr),
    /// A call or deploy has taken it: 0.
    Spent,
}

pub(crate) fn pending_value(body: &[crate::ast::TestStep], at: usize) -> PendingValue<'_> {
    for (i, step) in body[..at].iter().enumerate().rev() {
        if takes_value(step) {
            return PendingValue::Spent;
        }
        if let Some(v) = step_sets_value(step) {
            return PendingValue::Set(i, v);
        }
    }
    PendingValue::Start
}

/// `expr`, evaluated at step `at`, with the values its `msg::value` reads.
pub(crate) fn with_pending_values<'a>(
    body: &'a [crate::ast::TestStep],
    mut at: usize,
    expr: &'a crate::ast::Expr,
) -> Vec<&'a crate::ast::Expr> {
    let mut all = vec![expr];
    while reads_value(all[all.len() - 1]) {
        let PendingValue::Set(i, v) = pending_value(body, at) else { break };
        all.push(v);
        at = i;
    }
    all
}

/// Whether the value set at step `at` is fixed there under a name of its own:
/// something reads it before or in the expectations of the call that takes it,
/// or a later context step may change what it was computed from. Otherwise it
/// is written only at the call. The answer is the same for every value set for
/// one call. Preconditions are placed before the body and do not count.
pub(crate) fn value_is_bound(body: &[crate::ast::TestStep], at: usize) -> bool {
    use crate::ast::{ExprKind, TestStep};
    let start = body[..at].iter().rposition(takes_value).map_or(0, |i| i + 1);
    let Some(first) = (start..=at).find(|&i| step_sets_value(&body[i]).is_some()) else { return false };
    let taker = body[at..].iter().position(takes_value).map(|i| at + i);
    let end = taker.map_or(body.len(), |t| t + 1 + post_call_assertions(&body[t + 1..]).count());
    let read = body[first + 1..end]
        .iter()
        .filter(|s| !matches!(s, TestStep::Assume { .. }))
        .flat_map(crate::validate::step_expressions)
        .any(reads_value);
    let mut setup = body[first..taker.unwrap_or(body.len())].iter().filter(|s| matches!(s, TestStep::SetContext { .. }));
    let moved = setup
        .find(|s| {
            step_sets_value(s).is_some_and(|v| {
                mentions(v, &|kind| matches!(kind, ExprKind::MsgField(_) | ExprKind::SysField(_)))
            })
        })
        .is_some()
        && setup.next().is_some();
    read || moved
}

/// False only for a literal zero: any other value is checked when it is sent.
pub fn may_be_nonzero(value: &crate::ast::Expr) -> bool {
    !matches!(&value.kind, crate::ast::ExprKind::IntLiteral(n) if *n == cambrian_core::U256::ZERO)
}

/// Whether a `ctx { .. }` block sets a `msg::value` that may be non-zero.
pub fn context_may_send_value(context: &crate::ast::ContextSpec) -> bool {
    context
        .entries
        .iter()
        .any(|e| e.namespace == "msg" && e.field == "value" && e.value.as_ref().is_none_or(may_be_nonzero))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::ExpectThrowRef;

    #[test]
    fn known_names_resolve_into_reserved_range() {
        let names: Vec<_> = known_platform_names().collect();
        assert_eq!(names.len(), PLATFORM_TABLE.len());
        for name in names {
            let code = code_for_platform_name(name).expect("table name resolves");
            assert!(is_reserved_platform_code(code), "{name} = {code}");
            assert_eq!(ExpectThrowRef::Platform(name.into()).resolved_code(), code);
        }
    }

    #[test]
    #[should_panic(expected = "must be rejected by V74")]
    fn unknown_platform_name_has_no_code() {
        ExpectThrowRef::Platform("NotAPlatformThrow".into()).resolved_code();
    }
}
