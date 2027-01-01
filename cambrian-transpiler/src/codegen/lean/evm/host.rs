// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! Lean codegen — calls outside the program (P9-3, C32, C33).
//!
//! A call to an `extern entity` route, a message to an `Address<E>` whose
//! identity is not known statically, and a value transfer to an address that is
//! not an in-program entity leave the program. Each goes through one total
//! `Cambrian.Generated.Host`, a structure with one function per such call kind
//! (named like the `Call` constructor of the message, `raw` for a transfer). The
//! project's `lean.external_calls` summaries become `Host.Respects`, a Prop on the
//! host; theorems whose traces reach an outside call quantify over hosts that
//! respect them.
//!
//! A route takes `(host : Cambrian.Generated.Host)` when it can reach an outside
//! call, directly or through in-program calls ([`needs_host`]).

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashSet};

use crate::ast::{Entity, Program, Route};
use crate::ir::checked::{Action, MessageTarget, TExprKind};

use super::super::core::types::{lower_type, LeanTypeCtx};
use super::super::LeanProfile;
use super::world::call_ctor_name;

/// The Lean name of the per-program host type.
pub const HOST_TY: &str = "Cambrian.Generated.Host";

/// A function of the host: one kind of call that leaves the program.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum HostField {
    /// A route of an `extern entity`.
    Extern(String, String),
    /// A route of a program entity reached through an `Address<E>` whose
    /// identity is unknown (owner ruling Q1(a)).
    Dispatch(String, String),
    /// A value transfer (with or without calldata) to an address that is not an
    /// in-program entity: the receiver's `receive` / `fallback`.
    Raw,
    /// [`HostField::Dispatch`] landing on program code the model does not run
    /// (another entity's live instance, an ambiguous address, a send kept on
    /// the host to avoid a cycle). Always `havoc_all` (ruling Q6).
    DispatchInProgram(String, String),
    /// [`HostField::Raw`] landing on a live program instance whose code the
    /// model does not run. Always `havoc_all` (ruling Q6).
    RawInProgram,
}

impl HostField {
    pub fn name(&self) -> String {
        match self {
            HostField::Extern(e, r) | HostField::Dispatch(e, r) => call_ctor_name(e, r),
            HostField::Raw => "raw".into(),
            HostField::DispatchInProgram(e, r) => format!("{}_inProgram", call_ctor_name(e, r)),
            HostField::RawInProgram => "rawInProgram".into(),
        }
    }

    /// The summary scope key of this call: `Entity.route`, or `None` for a
    /// raw transfer.
    pub fn scope(&self) -> Option<(&str, &str)> {
        match self {
            HostField::Extern(e, r) | HostField::Dispatch(e, r) => Some((e, r)),
            HostField::Raw | HostField::DispatchInProgram(..) | HostField::RawInProgram => None,
        }
    }
}

/// What the program sends outside itself, and which routes can reach it.
#[derive(Debug, Default)]
pub struct HostSites {
    pub fields: BTreeSet<HostField>,
    /// `(entity, route)` pairs that can reach an outside call.
    pub routes: HashSet<(String, String)>,
}

thread_local! {
    /// Keyed by the program and its checked form; holding the `Rc` keeps that
    /// key from being reused by a later program.
    static SITES: RefCell<Option<(usize, std::rc::Rc<crate::ir::checked::TypedProgram>, std::rc::Rc<HostSites>)>> =
        const { RefCell::new(None) };
}

/// The outside calls of `program` (default profile; empty on the predictable
/// profile and before the program is checked).
pub fn host_sites(program: &Program) -> std::rc::Rc<HostSites> {
    if super::super::use_predictable_profile() {
        return std::rc::Rc::new(HostSites::default());
    }
    let Some(typed) = super::super::checked::typed_program(program) else {
        return std::rc::Rc::new(HostSites::default());
    };
    let key = program as *const Program as usize;
    let hit = SITES.with(|s| {
        s.borrow()
            .as_ref()
            .filter(|(k, t, _)| *k == key && std::rc::Rc::ptr_eq(t, &typed))
            .map(|(_, _, s)| s.clone())
    });
    if let Some(s) = hit {
        return s;
    }
    let sites = std::rc::Rc::new(compute(program, &typed));
    SITES.with(|s| *s.borrow_mut() = Some((key, typed, sites.clone())));
    sites
}

/// Whether `route` of `entity` takes the host parameter.
pub fn needs_host(program: &Program, entity: &str, route: &str) -> bool {
    host_sites(program).routes.contains(&(entity.to_string(), route.to_string()))
}

/// `host ` when `route` of `entity` takes the host, for a call prefix.
pub fn host_arg(program: &Program, entity: &str, route: &str) -> &'static str {
    if needs_host(program, entity, route) {
        "host "
    } else {
        ""
    }
}

fn compute(program: &Program, typed: &crate::ir::checked::TypedProgram) -> HostSites {
    let mut sites = HostSites::default();
    // Direct outside calls, and the in-program call graph.
    let mut edges: BTreeMap<(String, String), BTreeSet<(String, String)>> = BTreeMap::new();
    let mut direct: HashSet<(String, String)> = HashSet::new();
    for entity in &program.entities {
        for route in &entity.routes {
            let Some(checked) = typed.route(&entity.name, &route.name) else { continue };
            let key = (entity.name.clone(), route.name.clone());
            let mut out = BTreeSet::new();
            let mut fields = BTreeSet::new();
            for phase in &checked.phases {
                walk(program, entity, &phase.actions, &mut out, &mut fields);
            }
            if !fields.is_empty() {
                direct.insert(key.clone());
            }
            sites.fields.extend(fields);
            edges.insert(key, out);
        }
    }
    let mut reach = direct;
    loop {
        let before = reach.len();
        for (caller, callees) in &edges {
            if !reach.contains(caller) && callees.iter().any(|c| reach.contains(c)) {
                reach.insert(caller.clone());
            }
        }
        if reach.len() == before {
            break;
        }
    }
    sites.routes = reach;
    sites
}

fn walk(
    program: &Program,
    entity: &Entity,
    actions: &[Action],
    out: &mut BTreeSet<(String, String)>,
    fields: &mut BTreeSet<HostField>,
) {
    for a in actions {
        match a {
            Action::If(_, t, f) => {
                walk(program, entity, t, out, fields);
                walk(program, entity, f, out, fields);
            }
            Action::For(_, _, body) => walk(program, entity, body, out, fields),
            Action::Send { message: Some((message, target)), dest, .. }
            | Action::Capture { message, target, dest, .. } => match target {
                MessageTarget::Entity(name) => match &dest.kind {
                    TExprKind::EntityAddress { .. } => {
                        out.insert((name.clone(), message.clone()));
                    }
                    _ => {
                        fields.insert(HostField::Dispatch(name.clone(), message.clone()));
                        fields.insert(HostField::DispatchInProgram(name.clone(), message.clone()));
                    }
                },
                MessageTarget::Extern(name) => {
                    fields.insert(HostField::Extern(name.clone(), message.clone()));
                }
                MessageTarget::Untyped => {}
            },
            Action::Send { message: None, dest, value, data, .. } => match (&dest.kind, data) {
                (TExprKind::EntityAddress { entity: callee, .. }, None) => {
                    let payable = program
                        .entities
                        .iter()
                        .find(|e| e.name == *callee)
                        .and_then(super::send::resolve_payable_entry_route);
                    if let (Some(route), Some(_)) = (payable, value) {
                        out.insert((callee.clone(), route.name.clone()));
                    }
                }
                (TExprKind::EntityAddress { .. }, Some(_)) => {}
                _ => {
                    fields.insert(HostField::Raw);
                    fields.insert(HostField::RawInProgram);
                }
            },
            Action::Deploy { entity: name, .. } => {
                if let Some(init) = program
                    .entities
                    .iter()
                    .find(|e| e.name == *name)
                    .and_then(|e| e.routes.iter().find(|r| crate::ast::is_init_route(r)))
                {
                    out.insert((name.clone(), init.name.clone()));
                }
            }
            Action::CallRoute { name, .. } => {
                out.insert((entity.name.clone(), name.clone()));
            }
            _ => {}
        }
    }
}

/// A summary kind of `lean.external_calls` (design §6.5).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Summary {
    HavocAll,
    HavocOthers,
    Nondet,
    Unreachable,
}

impl Summary {
    pub fn parse(s: &str) -> Option<Self> {
        Some(match s {
            "havoc_all" => Summary::HavocAll,
            "havoc_others" => Summary::HavocOthers,
            "nondet" => Summary::Nondet,
            "unreachable" => Summary::Unreachable,
            _ => return None,
        })
    }
}

/// The summary of `field`: `Entity.route`, then `Entity._`, then
/// `raw_transfers` for a raw transfer, then `default`, then the built-in
/// default (`nondet` for a view route, `havoc_all` otherwise).
pub fn summary_of(program: &Program, field: &HostField, config: Option<&crate::project::ExternalCallsConfig>) -> Summary {
    let get = |s: &Option<String>| s.as_deref().and_then(Summary::parse);
    if matches!(field, HostField::DispatchInProgram(..) | HostField::RawInProgram) {
        return Summary::HavocAll;
    }
    if let Some(cfg) = config {
        match field.scope() {
            Some((e, r)) => {
                for key in [format!("{e}.{r}"), format!("{e}._")] {
                    if let Some(s) = cfg.routes.get(&key).and_then(|s| Summary::parse(s)) {
                        return s;
                    }
                }
            }
            None => {
                if let Some(s) = get(&cfg.raw_transfers) {
                    return s;
                }
            }
        }
        if let Some(s) = get(&cfg.default) {
            return s;
        }
    }
    if field_is_view(program, field) {
        Summary::Nondet
    } else {
        Summary::HavocAll
    }
}

fn field_is_view(program: &Program, field: &HostField) -> bool {
    match field {
        HostField::Extern(e, r) => program
            .extern_entities
            .iter()
            .find(|x| x.name == *e)
            .and_then(|x| x.routes.iter().find(|x| x.name == *r))
            .is_some_and(|x| x.is_view),
        HostField::Dispatch(e, r) => program
            .entities
            .iter()
            .find(|x| x.name == *e)
            .and_then(|x| x.routes.iter().find(|x| x.name == *r))
            .is_some_and(|x| x.is_view),
        HostField::Raw | HostField::DispatchInProgram(..) | HostField::RawInProgram => false,
    }
}

/// Parameter types and result type of a host function's message.
fn field_signature(program: &Program, field: &HostField, profile: LeanProfile) -> (Vec<String>, Option<String>) {
    let lower = |params: &[crate::ast::Param], ret: &Option<crate::ast::Type>, tc: &LeanTypeCtx<'_>| {
        (params.iter().map(|p| lower_type(&p.ty, tc)).collect(), ret.as_ref().map(|t| lower_type(t, tc)))
    };
    match field {
        HostField::Extern(e, r) => {
            let x = program.extern_entities.iter().find(|x| x.name == *e).expect("extern entity");
            let route = x.routes.iter().find(|x| x.name == *r).expect("extern route");
            lower(&route.params, &route.return_type, &LeanTypeCtx::top_level(program, profile))
        }
        HostField::Dispatch(e, r) | HostField::DispatchInProgram(e, r) => {
            let entity = program.entities.iter().find(|x| x.name == *e).expect("entity");
            let route: &Route = entity.routes.iter().find(|x| x.name == *r).expect("route");
            let tc = LeanTypeCtx::for_entity(program, &entity.name, &entity.records, &entity.enums, &entity.type_aliases, profile);
            lower(&route.params, &route.return_type, &tc)
        }
        HostField::Raw | HostField::RawInProgram => (Vec::new(), None),
    }
}

/// `Cambrian/Generated/Host.lean`: the host structure and `Host.Respects`, or
/// nothing when no call leaves the program.
pub fn gen_host_module(
    program: &Program,
    profile: LeanProfile,
    config: Option<&crate::project::ExternalCallsConfig>,
) -> String {
    let sites = host_sites(program);
    if sites.fields.is_empty() {
        return String::new();
    }
    let world = "Cambrian.Generated.World";
    let mut out = String::new();
    out.push_str("/-\n  Auto-generated host for calls outside the program (P9-3).\n-/\n\n");
    out.push_str("import Cambrian.Prelude\nimport Cambrian.Generated.World\n\n");
    out.push_str("set_option linter.unusedVariables false\n\n");
    out.push_str("namespace Cambrian.Generated\n\n");
    out.push_str(
        "/-- The rest of the chain, as a call leaving the program sees it: one total\n    \
         function per kind of outside call. Each takes the world after the caller's\n    \
         log entry and value transfer, the callee's message (`sender` is the caller,\n    \
         `value` the call value) and the destination, and returns any world and\n    \
         return data, or a revert. `Host.Respects` constrains it by the project's\n    \
         `lean.external_calls` summaries. -/\n",
    );
    out.push_str("structure Host where\n");
    let mut respects = Vec::new();
    let mut witness = Vec::new();
    for field in &sites.fields {
        let (params, ret) = field_signature(program, field, profile);
        let result = match &ret {
            Some(r) => format!("{world} × {r}"),
            None => world.to_string(),
        };
        let mut ty = format!("{world} → Cambrian.MsgCtx → Cambrian.Address");
        for p in &params {
            ty.push_str(&format!(" → ({p})"));
        }
        let name = field.name();
        let what = match field {
            HostField::Extern(e, r) => format!("`{e}.{r}` (extern route)"),
            HostField::Dispatch(e, r) => format!("`{e}.{r}` at an `Address<{e}>` of unknown identity"),
            HostField::Raw => "a value transfer to an address outside the program".to_string(),
            HostField::DispatchInProgram(e, r) => {
                format!("`{e}.{r}` at an `Address<{e}>` held by program code the model does not run (always `havoc_all`)")
            }
            HostField::RawInProgram => {
                "a value transfer to a live program instance whose code the model does not run (always `havoc_all`)".to_string()
            }
        };
        out.push_str(&format!("  /-- {what} -/\n  {name} : {ty} → Except Cambrian.ThrowCode ({result})\n"));
        let summary = summary_of(program, field, config);
        respects.push(respects_conjunct(&name, &params, ret.as_deref(), summary));
        witness.push(witness_field(&name, params.len(), ret.is_some(), summary));
    }
    out.push('\n');
    out.push_str("instance : Inhabited Host :=\n  ⟨{");
    let defaults: Vec<String> = sites
        .fields
        .iter()
        .map(|f| {
            let n = f.name();
            let (params, ret) = field_signature(program, f, profile);
            let binders = std::iter::once("w _ _".to_string()).chain(params.iter().map(|_| "_".to_string())).collect::<Vec<_>>().join(" ");
            let ok = if ret.is_some() { "(w, Inhabited.default)" } else { "w" };
            format!(" {n} := fun {binders} => .ok {ok}")
        })
        .collect();
    out.push_str(&defaults.join(","));
    out.push_str(" }⟩\n\n");
    out.push_str("/-- The project's `lean.external_calls` summaries as a constraint on the host.\n    ");
    out.push_str("Under every summary a call only appends to the ghost logs, its own calls\n    ");
    out.push_str("one level deeper (`WorldState.AppendsTo`). `havoc_all` adds nothing more;\n    ");
    out.push_str("`havoc_others` keeps this program's storage and does not lower the caller's\n    ");
    out.push_str("balance; `nondet` keeps the world; `unreachable` reverts with the platform\n    ");
    if sites.fields.iter().any(|f| matches!(f, HostField::DispatchInProgram(..) | HostField::RawInProgram)) {
        out.push_str("code for a call that must not happen. An `_inProgram` field reaches program\n    ");
        out.push_str("code the model does not run and is always `havoc_all`. -/\n");
    } else {
        out.push_str("code for a call that must not happen. -/\n");
    }
    out.push_str(&format!("def Host.Respects (host : Host) : Prop :=\n  {}\n\n", respects.join(" ∧\n  ")));
    if !profile.predictable {
        out.push_str(&host_witness(&witness));
    }
    out.push_str("end Cambrian.Generated\n");
    out
}

/// One field of `Host.respecting`: a revert for `unreachable`, otherwise the
/// unchanged world (and a default return value).
fn witness_field(name: &str, arity: usize, returns: bool, summary: Summary) -> String {
    let binders = std::iter::once("w _ _".to_string()).chain((0..arity).map(|_| "_".to_string())).collect::<Vec<_>>().join(" ");
    let body = match summary {
        Summary::Unreachable => format!(".error (Cambrian.ThrowCode.ofNat {})", crate::platform_throw::HOST_UNREACHABLE),
        _ if returns => ".ok (w, Inhabited.default)".to_string(),
        _ => ".ok w".to_string(),
    };
    format!("{name} := fun {binders} => {body}")
}

/// Default profile: a host that meets every summary, with the proof. The
/// Plausible overlay instantiates `∀ host, host.Respects → P host` at it
/// (`Testing/CambrianHarness.lean`), so a counterexample there is one of the
/// statement.
fn host_witness(fields: &[String]) -> String {
    // One field is one conjunct: `Respects` is then a bare `∀`, not a structure.
    let split = match fields.len() {
        1 => "unfold Host.Respects".to_string(),
        n => format!("refine ⟨{}⟩", vec!["?_"; n].join(", ")),
    };
    format!(
        "/-- A host that meets every summary: each outside call leaves the world as\n    \
         it is, or reverts where the summary is `unreachable`. -/\n\
         def Host.respecting : Host :=\n  {{ {} }}\n\n\
         theorem Host.respecting_respects : Host.respecting.Respects := by\n  \
         {split} <;> intros <;> simp_all [Host.respecting, Cambrian.WorldState.AppendsTo]\n\n",
        fields.join(",\n    ")
    )
}

fn respects_conjunct(name: &str, params: &[String], ret: Option<&str>, summary: Summary) -> String {
    let binders: String = params.iter().enumerate().map(|(i, t)| format!(" (a{i} : {t})")).collect();
    let args: String = (0..params.len()).map(|i| format!(" a{i}")).collect();
    let call = format!("host.{name} w ctx dest{args}");
    let head = format!("(∀ (w : Cambrian.Generated.World) (ctx : Cambrian.MsgCtx) (dest : Cambrian.Address){binders}");
    let (ok, w2) = match ret {
        Some(t) => ("(w', r)".to_string(), format!(" (r : {t})")),
        None => ("w'".to_string(), String::new()),
    };
    let logs = "Cambrian.WorldState.AppendsTo w w' ctx.depth";
    match summary {
        Summary::HavocAll => format!("{head} (w' : Cambrian.Generated.World){w2}, {call} = .ok {ok} → {logs})"),
        Summary::Nondet => format!("{head} (w' : Cambrian.Generated.World){w2}, {call} = .ok {ok} → w' = w)"),
        Summary::HavocOthers => format!(
            "{head} (w' : Cambrian.Generated.World){w2}, {call} = .ok {ok} → {logs} ∧ w'.storage = w.storage ∧ w.balances ctx.sender ≤ w'.balances ctx.sender)"
        ),
        Summary::Unreachable => format!(
            "{head}, {call} = .error (Cambrian.ThrowCode.ofNat {}))",
            crate::platform_throw::HOST_UNREACHABLE
        ),
    }
}

thread_local! {
    /// Set when a specification statement calls a route that takes the host.
    static USED: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// `host ` for a call to `route` of `entity` from a specification statement,
/// recording that the statement quantifies over the host.
pub fn spec_host_arg(program: &Program, entity: &str, route: &str) -> &'static str {
    let arg = host_arg(program, entity, route);
    if !arg.is_empty() {
        USED.with(|u| u.set(true));
    }
    arg
}

/// Records that the statement being built quantifies over the host.
pub fn mark_used() {
    USED.with(|u| u.set(true));
}

/// Starts a specification statement.
pub fn begin_statement() {
    USED.with(|u| u.set(false));
}

/// The binder line a statement that called a host route starts with
/// (`∀ host, host.Respects → …`), or nothing.
pub fn statement_binder(indent: &str) -> String {
    if USED.with(|u| u.replace(false)) {
        format!("{indent}∀ (host : {HOST_TY}), {HOST_TY}.Respects host →\n")
    } else {
        String::new()
    }
}
