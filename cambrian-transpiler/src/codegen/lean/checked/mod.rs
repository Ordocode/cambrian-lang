// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! Lean route printer over the checked IR (C45, C47), for both emission
//! profiles. Validation refuses every route the checked IR does not select.

mod expr;
mod route;
mod transform;

pub(crate) use expr::{print_closed_term, print_pure_fn_body, print_spec_prop, print_spec_term, spec_prop_status, spec_term_status, SpecFrame};
pub(crate) use route::{print_route_body, RouteShell};
pub(crate) use transform::{print_keys_update, print_transform_body, TransformDef};

use std::cell::RefCell;
use std::rc::Rc;

use crate::ast::Program;
use crate::ir::checked::{check_program, TypedProgram};
use crate::target::Domain;

thread_local! {
    /// The checked program of this run, keyed by the address of the
    /// `Program` it was checked from.
    static TYPED: RefCell<Option<(usize, Rc<TypedProgram>)>> = const { RefCell::new(None) };
}

/// Check `program` for this run. Called at each Lean backend entry point.
pub(crate) fn set_typed_program(program: &Program) {
    let typed = (program as *const Program as usize, Rc::new(check_program(program, Domain::Evm)));
    TYPED.with(|t| *t.borrow_mut() = Some(typed));
}

/// The checked program, when it was checked from this very `program`.
pub(crate) fn typed_program(program: &Program) -> Option<Rc<TypedProgram>> {
    let key = program as *const Program as usize;
    TYPED.with(|t| {
        t.borrow()
            .as_ref()
            .filter(|(k, _)| *k == key)
            .map(|(_, typed)| typed.clone())
    })
}

thread_local! {
    /// Which program `pure fn`s return `RouteResult` in this default-profile
    /// run, from the checked IR (P11b-6f); `None` keeps the AST analysis.
    static FAILING: RefCell<Option<std::collections::HashSet<String>>> = const { RefCell::new(None) };
}

/// Whether `name` fails, when this run decides it from the checked IR.
pub(crate) fn failing_override(name: &str) -> Option<bool> {
    FAILING.with(|f| f.borrow().as_ref().map(|set| set.contains(name)))
}

/// Decide the failing `pure fn`s of `program` from the checked IR for this run
/// (`None` for the predictable profile, which is frozen).
pub(crate) fn set_failing_pures(program: &Program, nat: bool, overflow_panic: bool, predictable: bool) {
    let set = (!predictable).then(|| checked_failing_pures(program, nat, overflow_panic));
    FAILING.with(|f| *f.borrow_mut() = set);
}

/// A program `pure fn` fails when its checked body prints a nested action,
/// callees first. One the checked IR does not print is refused (X01) by
/// validation, so its answer here is never used.
pub(crate) fn checked_failing_pures(program: &Program, nat: bool, overflow_panic: bool) -> std::collections::HashSet<String> {
    let typed = check_program(program, Domain::Evm);
    let mut set = std::collections::HashSet::new();
    for f in crate::analysis::pure_order::order_pure_fns(&program.pure_fns) {
        let fails = match typed.pure_fn(None, &f.name) {
            Some(c) => expr::pure_fn_body_lifts(program, c, nat, overflow_panic, &set).unwrap_or(false),
            None => false,
        };
        if fails {
            set.insert(f.name.clone());
        }
    }
    set
}
