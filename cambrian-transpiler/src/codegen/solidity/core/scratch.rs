// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! EVM codegen — per-emission scratch state (temp names, let-binding stack).

use std::cell::RefCell;
use std::collections::{BTreeSet, HashMap};

thread_local! {
    /// Test-codegen bridge: `generate_evm_tests` resets this once per program.
    static ACTIVE_SCRATCH: RefCell<EmitScratch> = RefCell::new(EmitScratch::new());
}

/// Per-program emission scratch: temp counter and let-binding type stack.
pub struct EmitScratch {
    let_binding_types: HashMap<String, Vec<String>>,
    /// Set when a route action emits `revert(...)` without binding locals
    /// (e.g. unsupported `let v = evm::unknown(...)`). Later `return` actions
    /// in the same route are skipped to avoid undeclared identifiers.
    route_unreachable: bool,
    /// Entity member Solidity types for the active route (named-send sig inference).
    entity_member_types: HashMap<String, String>,
    /// `(op tag, Solidity type)` of every wrapping helper referenced so far;
    /// emitted once at file scope after the program body is generated.
    wrapping_helpers: BTreeSet<(u8, String)>,
    /// `(owning entity, Solidity type)` of every structural-equality helper
    /// referenced so far; `None` owner means file scope.
    eq_helpers: BTreeSet<(Option<String>, String)>,
    /// `(owning entity, function name)` of every outlined `@macro` function,
    /// with its text; emitted in the entity's contract.
    macro_fns: std::collections::BTreeMap<(String, String), String>,
    /// The signatures seen for each `(entity, macro function base name)`.
    macro_sigs: HashMap<(String, String), Vec<String>>,
}

impl EmitScratch {
    pub fn new() -> Self {
        Self {
            let_binding_types: HashMap::new(),
            route_unreachable: false,
            entity_member_types: HashMap::new(),
            wrapping_helpers: BTreeSet::new(),
            eq_helpers: BTreeSet::new(),
            macro_fns: std::collections::BTreeMap::new(),
            macro_sigs: HashMap::new(),
        }
    }

    /// The function name for macro `base` with signature `sig` in `entity`,
    /// and whether its text is still to be recorded: each distinct signature
    /// of one macro gets its own function (`base`, `base_2`, ...).
    pub fn macro_fn_name(&mut self, entity: &str, base: &str, sig: &str) -> (String, bool) {
        let sigs = self.macro_sigs.entry((entity.to_owned(), base.to_owned())).or_default();
        if let Some(i) = sigs.iter().position(|s| s == sig) {
            let name = if i == 0 { base.to_owned() } else { format!("{base}_{}", i + 1) };
            return (name, false);
        }
        sigs.push(sig.to_owned());
        let i = sigs.len() - 1;
        (if i == 0 { base.to_owned() } else { format!("{base}_{}", i + 1) }, true)
    }

    pub fn record_macro_fn(&mut self, entity: &str, name: &str, text: String) {
        self.macro_fns.entry((entity.to_owned(), name.to_owned())).or_insert(text);
    }

    /// The outlined macro functions of `entity`, by name.
    pub fn take_macro_fns(&mut self, entity: &str) -> Vec<String> {
        let keys: Vec<_> = self.macro_fns.keys().filter(|(e, _)| e == entity).cloned().collect();
        keys.into_iter().filter_map(|k| self.macro_fns.remove(&k)).collect()
    }

    pub fn record_wrapping_helper(&mut self, tag: u8, sol_ty: &str) {
        self.wrapping_helpers.insert((tag, sol_ty.to_string()));
    }

    pub fn record_eq_helper(&mut self, owner: Option<String>, sol_ty: String) {
        self.eq_helpers.insert((owner, sol_ty));
    }

    pub fn take_eq_helpers(&mut self, owner: &Option<String>) -> BTreeSet<String> {
        let (mine, rest): (BTreeSet<_>, BTreeSet<_>) = std::mem::take(&mut self.eq_helpers)
            .into_iter()
            .partition(|(o, _)| o == owner);
        self.eq_helpers = rest;
        mine.into_iter().map(|(_, t)| t).collect()
    }

    pub fn take_wrapping_helpers(&mut self) -> BTreeSet<(u8, String)> {
        std::mem::take(&mut self.wrapping_helpers)
    }

    /// The structural-equality helper types recorded for `owner`, kept.
    pub fn eq_helper_types(&self, owner: &Option<String>) -> BTreeSet<String> {
        self.eq_helpers.iter().filter(|(o, _)| o == owner).map(|(_, t)| t.clone()).collect()
    }

    /// The wrapping helpers recorded so far, kept.
    pub fn wrapping_helper_set(&self) -> BTreeSet<(u8, String)> {
        self.wrapping_helpers.clone()
    }

    /// Adds the helper records of a scratch another printer used.
    pub fn absorb_helpers(&mut self, other: &EmitScratch) {
        self.wrapping_helpers.extend(other.wrapping_helpers.iter().cloned());
        self.eq_helpers.extend(other.eq_helpers.iter().cloned());
        for (k, v) in &other.macro_fns {
            self.macro_fns.entry(k.clone()).or_insert_with(|| v.clone());
        }
    }

    pub fn set_entity_member_types(&mut self, types: HashMap<String, String>) {
        self.entity_member_types = types;
    }

    pub fn clear_entity_member_types(&mut self) {
        self.entity_member_types.clear();
    }

    pub fn clear_route_unreachable(&mut self) {
        self.route_unreachable = false;
    }

    pub fn push_let_binding(&mut self, name: &str, ty: &str) {
        self.let_binding_types
            .entry(name.to_string())
            .or_default()
            .push(ty.to_string());
    }

    pub fn pop_let_binding(&mut self, name: &str) {
        if let Some(stack) = self.let_binding_types.get_mut(name) {
            stack.pop();
        }
    }

}

pub(crate) fn reset_active_scratch() {
    ACTIVE_SCRATCH.with(|c| *c.borrow_mut() = EmitScratch::new());
}

pub(crate) fn with_active_scratch<F, R>(f: F) -> R
where
    F: FnOnce(&RefCell<EmitScratch>) -> R,
{
    ACTIVE_SCRATCH.with(|c| f(c))
}
