// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! The address constants of one specification (plan
//! `lean-scenario-address-distinctness`).
//!
//! A generated Lean statement assumes that the CREATE2 address of each
//! instance it deploys differs from every address literal its scenario
//! mentions; the generated Foundry test asserts the same inequalities against
//! the factory's predictions. Both read the literals from here, from the
//! checked specification, so the two sides state the same pairs.
//!
//! A literal is collected when its checked type is an address (`address` or
//! `Address<E>`), possibly through a conversion or cast of an integer literal.
//! Zero is left out (callers state it separately), and so is any value of 160
//! bits or more: leaving a literal out only drops a premise, it never adds a
//! false one.

use crate::ir::checked::{CheckedSpec, TExpr, TExprKind};
use crate::ir::ty::{Scalar, Ty};
use cambrian_core::U256;
use std::collections::BTreeSet;

fn is_address(ty: &Ty) -> bool {
    matches!(ty, Ty::Scalar(Scalar::Address) | Ty::TypedAddress(_))
}

/// The integer literal `e` denotes, looking through conversions and casts.
fn literal_value(e: &TExpr) -> Option<U256> {
    match &e.kind {
        TExprKind::Int { value, negative: false } => Some(*value),
        TExprKind::Convert(_, inner) | TExprKind::Cast(_, inner) => literal_value(inner),
        _ => None,
    }
}

fn collect(e: &TExpr, out: &mut BTreeSet<U256>) {
    if is_address(&e.ty) {
        if let Some(v) = literal_value(e) {
            // Below 2^160: the high word holds at most 32 bits.
            if !v.is_zero() && v.hi >> 32 == 0 {
                out.insert(v);
            }
            return;
        }
    }
    for c in e.children() {
        collect(c, out);
    }
}

/// The nonzero address literals of the specifications, ascending, without
/// duplicates. Pass every checked spec of one owner.
pub fn address_literals<'a>(specs: impl IntoIterator<Item = &'a CheckedSpec>) -> Vec<U256> {
    let mut out = BTreeSet::new();
    for spec in specs {
        for e in spec.exprs.values() {
            collect(e, &mut out);
        }
        for e in spec.map_keys.values() {
            collect(e, &mut out);
        }
    }
    out.into_iter().collect()
}

/// `v` as a decimal numeral (both backends spell address literals by value).
pub fn decimal(v: &U256) -> String {
    v.to_display_decimal()
}

/// Whether the scenario's subject exists before its first step: every
/// scenario except one whose body deploys the subject entity itself (Lean's
/// prefix installs it then; Foundry's `setUp` or the first init call deploys
/// it at the same identity). Both backends state the subject's distinctness
/// exactly when this holds.
pub fn subject_precedes_body(subject: &str, steps: &[crate::ast::TestStep]) -> bool {
    !steps.iter().any(|s| matches!(s, crate::ast::TestStep::DeployPeer { entity, .. } if entity == subject))
}
