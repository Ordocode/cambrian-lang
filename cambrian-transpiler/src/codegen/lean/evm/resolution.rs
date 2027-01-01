// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! Lean codegen — receiver resolution (plan `lean-receiver-resolution`).
//!
//! A message to an `Address<E>` whose identity is not known statically, and a
//! raw value transfer to an address that is not a static `E.address(..)`, look
//! the destination up in the World's live-instance lists at run time:
//!
//! * the address of exactly one live instance of the callee entity runs that
//!   entity's real route (a raw transfer: its payable entry route);
//! * an address held by some other live program instance, or by several, is
//!   program code the model does not run: the host's `_inProgram` field, always
//!   constrained as `havoc_all`;
//! * any other address is foreign code: the host under the user's summary.
//!
//! An edge that would close a cross-entity cycle is not resolved (owner ruling
//! Q2a): resolving it would merge the entities' routes into a `partial def`
//! SCC (B-15). Such a call site keeps the host, split as above.
//!
//! Default profile only; the predictable profile is frozen (R1).

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use crate::ast::{Entity, Program};
use crate::ir::checked::{Action, MessageTarget, TExprKind};

/// Receiver resolution for one program.
#[derive(Debug, Default)]
pub struct Resolution {
    /// The program has a dynamic typed send or a dynamic raw transfer, so the
    /// World keeps live-instance lists and the host has `_inProgram` fields.
    pub active: bool,
    /// `(caller, callee)` entity edges whose dynamic sends run the callee's
    /// real route.
    pub resolved: BTreeSet<(String, String)>,
    /// `(caller, callee)` entity edges that only exist through dynamic sends
    /// kept on the host; they are not route-module dependencies.
    pub kept_only: BTreeSet<(String, String)>,
}

thread_local! {
    static CACHE: RefCell<Option<(usize, Rc<crate::ir::checked::TypedProgram>, Rc<Resolution>)>> =
        const { RefCell::new(None) };
}

/// The receiver resolution of `program` (inactive on the predictable profile
/// and before the program is checked).
pub fn resolution(program: &Program) -> Rc<Resolution> {
    if super::super::use_predictable_profile() {
        return Rc::new(Resolution::default());
    }
    let Some(typed) = super::super::checked::typed_program(program) else {
        return Rc::new(Resolution::default());
    };
    let key = program as *const Program as usize;
    let hit = CACHE.with(|c| {
        c.borrow().as_ref().filter(|(k, t, _)| *k == key && Rc::ptr_eq(t, &typed)).map(|(_, _, r)| r.clone())
    });
    if let Some(r) = hit {
        return r;
    }
    let r = Rc::new(compute(program, &typed));
    CACHE.with(|c| *c.borrow_mut() = Some((key, typed, r.clone())));
    r
}

/// Whether the World keeps live-instance lists for `program`.
pub fn active(program: &Program) -> bool {
    resolution(program).active
}

/// Whether a dynamic send from `caller` to `callee` runs the callee's route.
pub fn resolves(program: &Program, caller: &str, callee: &str) -> bool {
    resolution(program).resolved.contains(&(caller.to_string(), callee.to_string()))
}

/// The payable entry route a raw transfer with value and no calldata runs on a
/// live instance of `entity`, when it has one.
pub fn raw_entry_route(entity: &Entity) -> Option<&crate::ast::Route> {
    super::send::resolve_payable_entry_route(entity)
}

/// Route-module dependencies of `entity` under resolution: the analysis
/// dependencies without callees reached only through kept dynamic sends, plus
/// the callees of resolved ones.
pub fn adjust_send_deps(program: &Program, entity: &str, deps: &mut Vec<String>) {
    let r = resolution(program);
    if !r.active {
        return;
    }
    deps.retain(|d| !r.kept_only.contains(&(entity.to_string(), d.clone())));
    for (caller, callee) in &r.resolved {
        if caller == entity && !deps.contains(callee) {
            deps.push(callee.clone());
        }
    }
    deps.sort();
    deps.dedup();
}

#[derive(Default)]
struct Edges {
    statics: BTreeSet<(String, String)>,
    dynamics: BTreeSet<(String, String)>,
    active: bool,
}

fn compute(program: &Program, typed: &crate::ir::checked::TypedProgram) -> Resolution {
    let mut edges = Edges::default();
    for entity in &program.entities {
        for route in &entity.routes {
            let Some(checked) = typed.route(&entity.name, &route.name) else { continue };
            for phase in &checked.phases {
                walk(program, entity, &phase.actions, &mut edges);
            }
        }
    }
    let mut out = Resolution { active: edges.active, ..Resolution::default() };
    if !out.active {
        return out;
    }
    // Every edge the routes can take, including the analysis's own module
    // dependencies, so a resolved edge never closes a cycle in the final graph.
    let mut graph: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let analysis = crate::analysis::ProgramGraphs::build_for_lean(program, false);
    for e in &program.entities {
        for d in analysis.send_deps(&e.name) {
            graph.entry(e.name.clone()).or_default().insert(d.clone());
        }
    }
    for (a, b) in edges.statics.iter().chain(&edges.dynamics) {
        graph.entry(a.clone()).or_default().insert(b.clone());
    }
    for (a, b) in &edges.dynamics {
        if a != b && !reaches(&graph, b, a) {
            out.resolved.insert((a.clone(), b.clone()));
        } else if !edges.statics.contains(&(a.clone(), b.clone())) {
            out.kept_only.insert((a.clone(), b.clone()));
        }
    }
    out
}

fn reaches(graph: &BTreeMap<String, BTreeSet<String>>, from: &str, to: &str) -> bool {
    let mut seen = BTreeSet::new();
    let mut stack = vec![from.to_string()];
    while let Some(n) = stack.pop() {
        if n == to {
            return true;
        }
        if !seen.insert(n.clone()) {
            continue;
        }
        if let Some(next) = graph.get(&n) {
            stack.extend(next.iter().cloned());
        }
    }
    false
}

fn walk(program: &Program, entity: &Entity, actions: &[Action], edges: &mut Edges) {
    let me = entity.name.clone();
    for a in actions {
        match a {
            Action::If(_, t, f) => {
                walk(program, entity, t, edges);
                walk(program, entity, f, edges);
            }
            Action::For(_, _, body) => walk(program, entity, body, edges),
            Action::Send { message: Some((_, MessageTarget::Entity(name))), dest, .. }
            | Action::Capture { target: MessageTarget::Entity(name), dest, .. } => match &dest.kind {
                TExprKind::EntityAddress { .. } => {
                    edges.statics.insert((me.clone(), name.clone()));
                }
                _ => {
                    edges.active = true;
                    edges.dynamics.insert((me.clone(), name.clone()));
                }
            },
            Action::Send { message: None, dest, value, data, .. } => match &dest.kind {
                TExprKind::EntityAddress { entity: callee, .. } => {
                    edges.statics.insert((me.clone(), callee.clone()));
                }
                _ => {
                    edges.active = true;
                    if value.is_some() && data.is_none() {
                        for e in program.entities.iter().filter(|e| raw_entry_route(e).is_some()) {
                            edges.dynamics.insert((me.clone(), e.name.clone()));
                        }
                    }
                }
            },
            Action::Deploy { entity: name, .. } => {
                edges.statics.insert((me.clone(), name.clone()));
            }
            _ => {}
        }
    }
}
