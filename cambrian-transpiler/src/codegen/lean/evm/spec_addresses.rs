// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! Address-distinctness premises of a generated statement (plan
//! `lean-scenario-address-distinctness`, default profile only).
//!
//! `Entity.address id` is an opaque CREATE2 address, so a statement that
//! deploys instances cannot decide the address comparisons its routes make.
//! When an instance's identity is bound, the statement assumes its address
//! differs from zero, from every address literal of the scenario and from the
//! instances bound before it:
//!
//! * other entity: `Cambrian.AddressPremise (E.address i) (F.address j) →`;
//! * same entity: `i ≠ j → Cambrian.AddressPremise (E.address i) (E.address j) →`, so a scenario that
//!   deploys one identity twice gets a trivially true premise, never a false
//!   one. Equal identity terms get none.
//!
//! The generated Foundry test asserts the literal and cross-entity pairs
//! against the factory's predictions (`evm_test_codegen`), so a premise that
//! is false on EVM shows up as a red Forge test.

use super::super::core::emitter::push_indent;
use cambrian_core::U256;
use std::cell::RefCell;

#[derive(Default)]
struct Statement {
    active: bool,
    literals: Vec<U256>,
    /// `(entity, instance variable, identity term)` in binding order.
    bound: Vec<(String, String, String)>,
    /// The first instance's zero premise, held back until there is something
    /// else to compare it with (a lone instance without literals gets none).
    deferred: Option<(String, String)>,
}

thread_local! {
    static STATEMENT: RefCell<Statement> = RefCell::new(Statement::default());
}

/// One statement's premises; dropping it ends the statement.
pub(crate) struct StatementGuard;

impl StatementGuard {
    /// `literals` are the scenario's address literals. `active` is false on
    /// the predictable profile: no premises at all.
    pub(crate) fn begin(active: bool, literals: Vec<U256>) -> Self {
        STATEMENT.with(|s| *s.borrow_mut() = Statement { active, literals, bound: Vec::new(), deferred: None });
        StatementGuard
    }
}

impl Drop for StatementGuard {
    fn drop(&mut self) {
        STATEMENT.with(|s| *s.borrow_mut() = Statement::default());
    }
}

/// The subject's instance line `let inst : E.Identity := …`, followed by the
/// subject's premises when the scenario's subject precedes its body
/// ([`crate::analysis::scenario_addresses::subject_precedes_body`]).
pub(crate) fn with_subject_premises(
    entity: &crate::ast::Entity,
    steps: &[crate::ast::TestStep],
    inst_line: String,
    indent: usize,
) -> String {
    if !crate::analysis::scenario_addresses::subject_precedes_body(&entity.name, steps) {
        return inst_line;
    }
    let premises = premises(&entity.name, "inst", &inst_line, indent);
    if premises.is_empty() {
        return inst_line;
    }
    // `emit_prefix_lets` indents the first line and ends the last one.
    let premises = premises.strip_suffix('\n').unwrap_or(&premises);
    format!("{inst_line}\n{premises}")
}

/// The identity term of an instance line `let x : E.Identity := TERM`.
fn identity_term(inst_line: &str) -> String {
    inst_line.split_once(":=").map(|(_, t)| t.trim().to_owned()).unwrap_or_default()
}

/// The premises for the instance `inst_var` of `entity`, just bound by
/// `inst_line`, each on its own line at `indent`.
pub(crate) fn premises(entity: &str, inst_var: &str, inst_line: &str, indent: usize) -> String {
    STATEMENT.with(|s| {
        let mut s = s.borrow_mut();
        if !s.active || s.bound.iter().any(|(_, v, _)| v == inst_var) {
            return String::new();
        }
        let term = identity_term(inst_line);
        // A first instance with no literal to compare against gets nothing
        // yet: its zero premise alone is noise on every lone-subject
        // statement. It is stated once a second instance is bound.
        if s.literals.is_empty() && s.bound.is_empty() {
            s.bound.push((entity.to_owned(), inst_var.to_owned(), term));
            s.deferred = Some((entity.to_owned(), inst_var.to_owned()));
            return String::new();
        }
        let me = format!("{entity}.address {inst_var}");
        let premise = |other: &str| format!("Cambrian.AddressPremise ({me}) ({other}) →");
        let mut lines = Vec::new();
        if let Some((e, v)) = s.deferred.take() {
            lines.push(format!("Cambrian.AddressPremise ({e}.address {v}) (0 : Cambrian.Address) →"));
        }
        lines.push(premise("0 : Cambrian.Address"));
        for v in &s.literals {
            lines.push(premise(&format!("{} : Cambrian.Address", v.to_display_decimal())));
        }
        for (e, v, t) in &s.bound {
            if e != entity {
                lines.push(premise(&format!("{e}.address {v}")));
            } else if *t != term {
                lines.push(format!("{inst_var} ≠ {v} → {}", premise(&format!("{e}.address {v}"))));
            }
        }
        s.bound.push((entity.to_owned(), inst_var.to_owned(), term));
        let mut out = String::new();
        for l in lines {
            push_indent(&mut out, indent);
            out.push_str(&l);
            out.push('\n');
        }
        out
    })
}
