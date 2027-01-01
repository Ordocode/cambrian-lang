// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! Shared Lean test/property step emission (B-17).
//!
//! Post-call `expect *` groups are flushed while `_result_N` / `w` are live,
//! each as `let __eK := <prop>`, and the leaf goal is their conjunction
//! ([`conjoin_props`]). Used by `lean_test` and `lean_property`.

use std::collections::{HashMap, HashSet};

use crate::ast::{Entity, Expr, ExprKind, FieldPath, PathSegment, Program, TestStep, Type};
use crate::graph::dfs_topo;

use super::super::core::emitter::push_indent;
use super::super::expr::{
    bitvec_width_of_type, collection_shape_of_type, gen_expr, sys_block_field, LeanExprCtx,
};
use super::world::{entity_field_name, resolve_event_ctor};
use super::spec_prefix::{format_init_instance_named, state_expr_named};
use super::super::route::{route_fail_mode, route_is_view};
use crate::codegen::evm_test_codegen::{find_init_route, is_init_route_call};

// ---------------------------------------------------------------------------
// Prop conjunction (shared with invariant `render_checks`)
// ---------------------------------------------------------------------------

/// Join already-rendered Prop strings with ` ∧ `; empty → `True`.
pub(crate) fn conjoin_props(pieces: &[String]) -> String {
    if pieces.is_empty() {
        "True".to_string()
    } else {
        pieces.join(" ∧ ")
    }
}

// ---------------------------------------------------------------------------
// Events
// ---------------------------------------------------------------------------

/// The failure an `expect throw` / `expect panic` asserts.
#[derive(Debug, Clone)]
pub(crate) enum ThrowTarget {
    /// `expect throw N` / `expect throw platform::Name`.
    Code(u32),
    /// `expect panic C`.
    Panic(Expr),
    /// `expect throw Name(args)`.
    Custom { name: String, args: Vec<Expr> },
}

impl ThrowTarget {
    pub(crate) fn of(target: &crate::ast::ExpectThrowRef) -> Self {
        use crate::ast::ExpectThrowRef;
        match target {
            ExpectThrowRef::Panic(code) => ThrowTarget::Panic(code.clone()),
            ExpectThrowRef::Custom { name, args } => ThrowTarget::Custom { name: name.clone(), args: args.clone() },
            other => ThrowTarget::Code(other.resolved_code()),
        }
    }
}

/// `CambrianFactory.deploy*` admits only its owner (the test caller, whose
/// Lean sender is `MsgCtx.default.sender`) or a deployed contract. An init
/// call whose sender may be someone else is guarded on the owner; the
/// deployed-contract path is not modelled.
///
/// A call that may carry value to a route that takes none is guarded on the
/// value (see [`guard_native_value`]).
///
/// `total`: the route itself cannot fail; the guarded call lifts it into
/// `RouteResult`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum EntryGuard {
    Off,
    Factory { total: bool },
    Value { total: bool },
}

impl EntryGuard {
    /// `call` admitted by this guard, for the message `ctx_var`.
    fn wrap(self, ctx_var: &str, call: String) -> String {
        let (cond, total, code) = match self {
            EntryGuard::Off => return call,
            EntryGuard::Factory { total } => {
                ("sender = Cambrian.MsgCtx.default.sender", total, crate::platform_throw::FACTORY_UNAUTHORIZED)
            }
            EntryGuard::Value { total } => ("value = 0#256", total, crate::platform_throw::NON_PAYABLE_VALUE),
        };
        let admitted = if total { format!("Except.ok ({call})") } else { call };
        format!(
            "(if {ctx_var}.{cond} then {admitted} else Except.error (Cambrian.ThrowCode.ofNat {code}) : Cambrian.RouteResult _)"
        )
    }
}

/// Guards every call that takes a `msg { value }` which may be non-zero into a
/// route that accepts none: the EVM rejects it at entry, before the route's
/// own checks. `ctx_value` tells whether a `ctx { msg::value }` pin starts the
/// body; it is guarded on the first call, the one Foundry sends it with. The
/// value is taken by the next route call, as in [`bind_one_shot_msg_ctx`].
/// Deploys keep their own value policy. The frozen predictable profile is
/// not guarded.
pub(crate) fn guard_native_value(program: &Program, owner: &Entity, ctx_value: bool, events: &mut [SpecEvent]) {
    if crate::codegen::lean::use_predictable_profile() {
        return;
    }
    let mut pending = ctx_value;
    for ev in events {
        let (route_name, callee_entity) = match ev {
            SpecEvent::SetMsgCtx { fields, .. } => {
                if let Some(v) = crate::platform_throw::set_value(fields) {
                    pending = crate::platform_throw::may_be_nonzero(v);
                }
                continue;
            }
            SpecEvent::InstallPeer { peer_entity, .. } => {
                pending &= deploy_leaves_value(program, peer_entity);
                continue;
            }
            SpecEvent::RawCall { route_name, callee_entity, .. }
            | SpecEvent::WrappedCall { route_name, callee_entity, .. } => (route_name, callee_entity),
            _ => continue,
        };
        if !std::mem::take(&mut pending) {
            continue;
        }
        let callee = resolve_callee_entity(program, owner, callee_entity.as_deref());
        let Some(route) = callee.routes.iter().find(|r| r.name == *route_name) else { continue };
        if !crate::platform_throw::entry_rejects_value(callee, route) {
            continue;
        }
        match ev {
            SpecEvent::WrappedCall { entry_guard, .. } => *entry_guard = EntryGuard::Value { total: false },
            SpecEvent::RawCall { route_name, args, is_view, callee_entity, callee_inst } => {
                *ev = SpecEvent::WrappedCall {
                    route_name: std::mem::take(route_name),
                    args: std::mem::take(args),
                    is_view: *is_view,
                    callee_entity: callee_entity.take(),
                    callee_inst: callee_inst.take(),
                    entry_guard: EntryGuard::Value { total: true },
                };
            }
            _ => unreachable!(),
        }
    }
}

/// The event of a `msg { .. }` step at `at` of `body`.
pub(crate) fn msg_ctx_event(body: &[TestStep], at: usize, fields: &[(String, Expr)]) -> SpecEvent {
    SpecEvent::SetMsgCtx {
        fields: fields.to_vec(),
        bind_value: !crate::codegen::lean::use_predictable_profile()
            && crate::platform_throw::set_value(fields).is_some()
            && crate::platform_throw::value_is_bound(body, at),
    }
}

/// Ends every message value written to `ctx`, by a property's
/// `ctx { msg::value }` pin (`pinned`) or by a bound `msg { value }` step,
/// after the call or deploy that takes it, with the expectations on that call:
/// as under Foundry, it is sent once. Nothing is inserted when no step
/// follows. The frozen predictable profile keeps the pin for every call.
pub(crate) fn end_sent_values(program: &Program, pinned: bool, events: &mut Vec<SpecEvent>) {
    if crate::codegen::lean::use_predictable_profile() {
        return;
    }
    let mut carried = pinned;
    let mut i = 0;
    while i < events.len() {
        let taken = match &events[i] {
            SpecEvent::SetMsgCtx { bind_value, .. } => {
                carried |= bind_value;
                false
            }
            SpecEvent::RawCall { .. } | SpecEvent::WrappedCall { .. } => true,
            SpecEvent::InstallPeer { peer_entity, .. } => !deploy_leaves_value(program, peer_entity),
            _ => false,
        };
        i += 1;
        if taken && std::mem::take(&mut carried) {
            i += events[i..].iter().take_while(|ev| is_expect_event(ev)).count();
            if events[i..].iter().any(|ev| !matches!(ev, SpecEvent::Comment(_))) {
                events.insert(i, SpecEvent::ClearMsgValue);
            }
        }
    }
}

/// `term`, the print of `expr` at step `at` of a property body, placed before
/// the body: a `msg::value` it reads is the one pending at that step. `pinned`
/// tells whether the initial `ctx` carries a pin.
pub(crate) fn at_pending_value(
    body: &[TestStep],
    at: usize,
    pinned: bool,
    expr: &Expr,
    term: String,
    ctx: &LeanExprCtx<'_>,
) -> String {
    use crate::platform_throw::PendingValue;
    if crate::codegen::lean::use_predictable_profile() || !crate::platform_throw::reads_value(expr) {
        return term;
    }
    let value = match crate::platform_throw::pending_value(body, at) {
        PendingValue::Set(i, v) => {
            let v_term = super::spec_frame::print_context_field(v, ctx, "Cambrian.U256");
            at_pending_value(body, i, pinned, v, v_term, ctx)
        }
        PendingValue::Spent if pinned => "0#256".to_string(),
        PendingValue::Spent | PendingValue::Start => return term,
    };
    format!("(let ctx := {{ ctx with value := {value} }}; {term})")
}

/// Whether the install step of `deploy peer` leaves a pending `msg { value }`
/// for the call after it: the init call takes the value. A deploy without an
/// init route has no such call and takes the value itself.
fn deploy_leaves_value(program: &Program, peer: &str) -> bool {
    crate::codegen::lean::use_predictable_profile()
        || program.entities.iter().any(|e| e.name == peer && find_init_route(e).is_some())
}

/// The spec event for one route call: wrapped when the route can fail or the
/// call is factory-guarded.
pub(crate) fn call_event(
    route_name: &str,
    args: &[Expr],
    is_view: bool,
    callee_entity: Option<String>,
    callee_inst: Option<String>,
    fail: bool,
    guarded: bool,
) -> SpecEvent {
    let entry_guard = if guarded { EntryGuard::Factory { total: !fail } } else { EntryGuard::Off };
    if fail || guarded {
        SpecEvent::WrappedCall {
            route_name: route_name.to_string(),
            args: args.to_vec(),
            is_view,
            callee_entity,
            callee_inst,
            entry_guard,
        }
    } else {
        SpecEvent::RawCall {
            route_name: route_name.to_string(),
            args: args.to_vec(),
            is_view,
            callee_entity,
            callee_inst,
        }
    }
}

#[derive(Debug, Clone)]
pub(crate) enum SpecEvent {
    Let {
        name: String,
        ty: Option<Type>,
        value: Expr,
    },
    SetMsgCtx {
        fields: Vec<(String, Expr)>,
        /// The step's value is written to `ctx` here, for the reads before
        /// its call ([`crate::platform_throw::value_is_bound`]), instead of
        /// only in the message of that call.
        bind_value: bool,
    },
    SetSysCtx {
        fields: Vec<(String, Expr)>,
    },
    /// The world with the map pins whose keys the `let`s above bind.
    PinMaps(String),
    RawCall {
        route_name: String,
        args: Vec<Expr>,
        is_view: bool,
        callee_entity: Option<String>,
        callee_inst: Option<String>,
    },
    WrappedCall {
        route_name: String,
        args: Vec<Expr>,
        is_view: bool,
        callee_entity: Option<String>,
        callee_inst: Option<String>,
        entry_guard: EntryGuard,
    },
    /// The value `ctx` carries has been sent: later messages carry none
    /// ([`end_sent_values`]).
    ClearMsgValue,
    /// `deploy peer = Peer(...)` — install a second entity into `w`.
    InstallPeer {
        peer_entity: String,
        inst_var: String,
        args: Vec<Expr>,
        init_state: Vec<(String, Expr)>,
    },
    /// A successful `deploy` of the subject entity: later subject reads
    /// (`expect state`, member reads, `sys::address`) see this instance, as the
    /// EVM harness re-points its subject variable. Default profile only.
    RebindSubject {
        inst_var: String,
    },
    /// `expect emit Event(args)` before the next route call.
    ExpectEmit {
        event_name: String,
        args: Vec<Expr>,
    },
    ExpectState(Vec<(FieldPath, Expr)>),
    ExpectThrow {
        target: ThrowTarget,
    },
    ExpectReturn {
        value: Expr,
    },
    ExpectReturnTuple {
        values: Vec<Expr>,
    },
    ExpectReturnLens {
        path: FieldPath,
        value: Expr,
    },
    /// Boolean `expect <expr>`. `Ident("result")` is the preceding call's return.
    ExpectPred {
        cond: Expr,
    },
    /// Modelled raw value-transfers from `expect effects [~> dest, …]`
    /// (PM-005). Renders a real Prop over `w.balances`, never vacuous `True`.
    ExpectTransfers {
        dests: Vec<Expr>,
    },
    /// Effects were present but none are Lean-modelable (TVM platform /
    /// typed sends without a transfer log). Goal becomes `False` so lake
    /// cannot "prove" the test. Predictable profile only.
    ExpectEffectsUnmodelable,
    /// `expect effects [...]` on the default profile: the preceding call's
    /// direct calls, from the ghost call log, match the list exactly (P9, C6).
    ExpectEffects {
        elements: Vec<crate::ast::TestEffectElement>,
    },
    Comment(String),
}

/// Lower `expect effects [...]`. The default profile checks the call log
/// ([`SpecEvent::ExpectEffects`]); the predictable profile, whose routes keep
/// no call log, keeps the transfer props below (PM-005).
///
/// Raw `~> dest` entries become [`SpecEvent::ExpectTransfers`]. When the
/// list is non-empty but contains only unmodelable effects (typed sends /
/// platform / deploy), emit [`SpecEvent::ExpectEffectsUnmodelable`] so the
/// theorem goal is `False` rather than vacuous `True`. Empty `[]` stays a
/// comment (trivially holds).
pub(crate) fn lower_expect_effects(
    elements: &[crate::ast::TestEffectElement],
    diags: &mut Vec<super::spec::SpecDiag>,
    label: &str,
    profile: super::super::LeanProfile,
) -> Vec<SpecEvent> {
    use crate::ast::{TestEffect, TestEffectElement};

    if !profile.predictable {
        return vec![SpecEvent::ExpectEffects { elements: elements.to_vec() }];
    }

    if elements.is_empty() {
        return vec![SpecEvent::Comment(
            "expect effects []  ⇒  trivially holds (no effects asserted)".to_string(),
        )];
    }

    let mut dests = Vec::new();
    let mut unmodelable = 0usize;
    for el in elements {
        match el {
            TestEffectElement::Wildcard => {}
            TestEffectElement::Effect(TestEffect::Send {
                message: None,
                dest,
                ..
            }) => {
                // Raw value transfer `~> dest`.
                dests.push(dest.clone());
            }
            TestEffectElement::Effect(_) => {
                unmodelable += 1;
            }
        }
    }

    if !dests.is_empty() {
        if unmodelable > 0 {
            diags.push(super::spec::SpecDiag::warn(format!(
                "{label}: {unmodelable} non-transfer effect(s) in `expect effects` not yet modelled on Lean; transfer props still emitted",
            )));
        }
        return vec![SpecEvent::ExpectTransfers { dests }];
    }

    diags.push(super::spec::SpecDiag::warn(format!(
        "{label}: `expect effects [...]` has no Lean-modelable raw transfers — refusing vacuous True (goal := False)",
    )));
    vec![SpecEvent::ExpectEffectsUnmodelable]
}

// ---------------------------------------------------------------------------
// Emit context
// ---------------------------------------------------------------------------

pub(crate) struct SpecStepCtx<'a> {
    pub program: &'a Program,
    pub entity: &'a Entity,
    pub params: HashSet<String>,
    pub lets: HashSet<String>,
    pub deploy_bindings: HashMap<String, (String, String)>,
    pub profile: super::super::LeanProfile,
}

/// Collect `deploy binding = Entity(...)` handles for spec lowering.
pub(crate) fn collect_deploy_bindings(steps: &[TestStep]) -> HashMap<String, (String, String)> {
    let mut map = HashMap::new();
    for step in steps {
        if let TestStep::DeployPeer { binding, entity, .. } = step {
            map.insert(binding.clone(), (entity.clone(), alloc_peer_inst(binding)));
        }
    }
    map
}

/// EVM `gen_deploy_peer` forwards `deploy peer = Entity(args…)` positional
/// args into the factory deploy / init route. Lean `InstallPeer` must run
/// the matching init route when args are present (LG-013 deploy-positional).
pub(crate) fn deploy_positional_init_event(
    program: &Program,
    peer_entity: &Entity,
    inst_var: &str,
    args: &[Expr],
) -> Option<SpecEvent> {
    // A deploy runs the init route whether or not it takes arguments
    // (EVM's factory `initialize`). The frozen predictable profile keeps
    // installing an argument-free deploy's state without running it.
    if args.is_empty() && crate::codegen::lean::use_predictable_profile() {
        return None;
    }
    let route = find_init_route(peer_entity)?;
    let fail = route_fail_mode(program, peer_entity, route);
    let view = route_is_view(route);
    Some(call_event(
        &route.name,
        args,
        view,
        Some(peer_entity.name.clone()),
        Some(inst_var.to_string()),
        fail,
        false,
    ))
}

pub(crate) fn init_call_folded_into_deploy(
    peer_entity: &Entity,
    route: &str,
    binding: &str,
    deploy_init_applied: &HashSet<String>,
) -> bool {
    deploy_init_applied.contains(binding) && is_init_route_call(peer_entity, route)
}

/// After `deploy binding = <owner>(...)`, bare `call route()` on the spec owner
/// must target the deployed instance (`pair_inst`), not the prefix `inst`
/// (INT-004 / LG-013 follow-up).
pub(crate) fn note_sut_deploy_instance(
    active: &mut Option<String>,
    owner_entity: &str,
    peer_entity: &str,
    inst_var: &str,
) {
    if peer_entity == owner_entity {
        *active = Some(inst_var.to_string());
    }
}

/// The events of `deploy <binding> = <peer>(args) with { init_state }`: the
/// install, the subject rebinding when `peer` is the subject entity and the
/// deploy is not expected to revert, then the positional init call. Returns
/// whether an init call was emitted.
#[allow(clippy::too_many_arguments)]
pub(crate) fn push_deploy_events(
    program: &Program,
    owner_entity: &str,
    peer: &str,
    inst_var: &str,
    args: &[Expr],
    init_state: &[(String, Expr)],
    following: &[crate::ast::TestStep],
    events: &mut Vec<SpecEvent>,
) -> (bool, bool) {
    let init_ev = program
        .entities
        .iter()
        .find(|e| e.name == peer)
        .and_then(|e| deploy_positional_init_event(program, e, inst_var, args));
    // A deploy whose init route is expected to throw leaves no instance on
    // EVM: later subject calls keep their target.
    let default_profile = !crate::codegen::lean::use_predictable_profile();
    let reverted = default_profile
        && init_ev.is_some()
        && crate::platform_throw::call_expects_throw(following);
    events.push(SpecEvent::InstallPeer {
        peer_entity: peer.to_string(),
        inst_var: inst_var.to_string(),
        args: args.to_vec(),
        init_state: init_state.to_vec(),
    });
    if default_profile && !reverted && peer == owner_entity {
        events.push(SpecEvent::RebindSubject { inst_var: inst_var.to_string() });
    }
    let applied = init_ev.is_some();
    if let Some(ev) = init_ev {
        events.push(ev);
    }
    (applied, reverted)
}

pub(crate) fn sut_self_call_instance(active: &Option<String>) -> Option<String> {
    active.clone()
}

impl SpecStepCtx<'_> {
    pub(crate) fn expr_ctx(&self) -> LeanExprCtx<'_> {
        LeanExprCtx::for_spec(
            self.program,
            self.entity,
            spec_state_var(self.entity),
            self.params.clone(),
            self.lets.clone(),
            self.profile,
        )
        .with_world("w", "inst")
        .with_deploy_bindings(self.deploy_bindings.clone())
    }
}

pub(crate) fn spec_state_var(entity: &Entity) -> String {
    format!(
        "(Cambrian.Generated.World.{} w inst)",
        entity_field_name(&entity.name),
    )
}

/// Stable `let <binding>_inst` name for a `deploy <binding> = …` step. The
/// suffix already keeps it apart from the generated names of the statement.
pub(crate) fn alloc_peer_inst(binding: &str) -> String {
    format!(
        "{}_inst",
        super::super::core::types::lean_field_ident(binding)
    )
}

/// Resolve the callee entity for a spec route call (`None` → theorem owner).
pub(crate) fn resolve_callee_entity<'a>(
    program: &'a Program,
    owner: &'a Entity,
    callee_entity: Option<&str>,
) -> &'a Entity {
    if let Some(name) = callee_entity {
        program
            .entities
            .iter()
            .find(|e| e.name == name)
            .unwrap_or(owner)
    } else {
        owner
    }
}

struct EmitState {
    result_idx: usize,
    expect_idx: usize,
    throw_arm_idx: usize,
    /// Names of `__eK` binders already emitted (final goal joins these).
    expect_names: Vec<String>,
    /// Binder for the most recent view return (`_result_N`), if any.
    current_result: Option<String>,
    /// Declared return type of the route behind `current_result`.
    current_result_ty: Option<Type>,
    /// One-shot `msg { value: N }` for the next route call only (W2-BC-04a).
    pending_msg_value: Option<String>,
    /// Frozen predictable profile: the last pre-call `expect emit`, rendered
    /// after the next route call (W2-BC-06).
    pending_expect_emits: Vec<(String, Vec<Expr>)>,
    /// Default profile: the pre-call `expect emit`s, each bound to an
    /// `__evN` where it is written (`None` for an unknown event), consumed by
    /// the next route call.
    pending_emit_binders: Vec<Option<String>>,
    /// One of them names an event whose log another declaration shares, so the
    /// call's events are compared by their log (`Event.canon`).
    emits_by_log: bool,
    /// `events_N`, the event-log length before the most recent route call,
    /// with the expected events that call must append, as an ordered
    /// subsequence (Foundry's `expectEmit`).
    call_emits: Option<(String, Vec<Option<String>>)>,
    events_idx: usize,
    emit_binder_idx: usize,
    /// `calls_N`, the call-log length before the most recent route call,
    /// when an `expect effects` of that call reads it (P9).
    calls_mark: Option<String>,
    calls_idx: usize,
    /// A `sys { origin }` is in force: a later `msg { sender }` keeps it, as
    /// Foundry's prank does.
    origin_pinned: bool,
}

impl EmitState {
    fn new() -> Self {
        Self {
            result_idx: 0,
            expect_idx: 0,
            throw_arm_idx: 0,
            expect_names: Vec::new(),
            current_result: None,
            current_result_ty: None,
            pending_msg_value: None,
            origin_pinned: false,
            pending_expect_emits: Vec::new(),
            pending_emit_binders: Vec::new(),
            emits_by_log: false,
            call_emits: None,
            events_idx: 0,
            emit_binder_idx: 0,
            calls_mark: None,
            calls_idx: 0,
        }
    }

    fn alloc_throw_arm(&mut self) -> String {
        let name = format!("thrown_{}", self.throw_arm_idx);
        self.throw_arm_idx += 1;
        name
    }

    fn alloc_result(&mut self, ty: Option<Type>) -> String {
        let name = format!("_result_{}", self.result_idx);
        super::spec_frame::set_result(&name);
        self.result_idx += 1;
        self.current_result = Some(name.clone());
        self.current_result_ty = ty;
        name
    }

    fn alloc_expect(&mut self) -> String {
        let name = format!("__e{}", self.expect_idx);
        self.expect_idx += 1;
        self.expect_names.push(name.clone());
        name
    }
}

// ---------------------------------------------------------------------------
// Throw target
// ---------------------------------------------------------------------------

/// Moves each `expect throw` right behind the call it belongs to, so the checks
/// written before it are kept in the error branch like the ones after it.
pub(crate) fn throws_first(events: &mut [SpecEvent]) {
    let mut call = None;
    for i in 0..events.len() {
        match &events[i] {
            SpecEvent::WrappedCall { .. } => call = Some(i),
            SpecEvent::ExpectThrow { .. } => {
                if let Some(c) = call.take() {
                    events[c + 1..=i].rotate_right(1);
                }
            }
            SpecEvent::ExpectState(_) | SpecEvent::ExpectPred { .. } | SpecEvent::ExpectEffects { .. }
            | SpecEvent::ExpectTransfers { .. } => {}
            _ => call = None,
        }
    }
}

/// Pair each `WrappedCall` with the next `expect throw N` on the linear spine
/// (success expects between call and throw are skipped).
pub(crate) fn collect_throw_targets(events: &[SpecEvent]) -> HashMap<usize, ThrowTarget> {
    let mut map = HashMap::new();
    let mut pending_wrapped: Option<usize> = None;
    for (i, ev) in events.iter().enumerate() {
        match ev {
            SpecEvent::WrappedCall { .. } => pending_wrapped = Some(i),
            SpecEvent::ExpectThrow { target } => {
                if let Some(idx) = pending_wrapped {
                    map.insert(idx, target.clone());
                }
                pending_wrapped = None;
            }
            SpecEvent::RawCall { .. } => pending_wrapped = None,
            _ => {}
        }
    }
    map
}

/// Index after the `expect throw` paired with `call_idx`, if any.
fn index_after_throw_pair(events: &[SpecEvent], call_idx: usize) -> Option<usize> {
    let mut i = call_idx + 1;
    while i < events.len() {
        match &events[i] {
            SpecEvent::ExpectState(_)
            | SpecEvent::ExpectReturn { .. }
            | SpecEvent::ExpectReturnTuple { .. }
            | SpecEvent::ExpectReturnLens { .. }
            | SpecEvent::ExpectPred { .. }
            | SpecEvent::ExpectTransfers { .. }
            | SpecEvent::ExpectEffectsUnmodelable
            | SpecEvent::ExpectEffects { .. } => i += 1,
            SpecEvent::ExpectThrow { .. } => return Some(i + 1),
            _ => return None,
        }
    }
    None
}

fn has_throw_continuation(events: &[SpecEvent], call_idx: usize) -> bool {
    index_after_throw_pair(events, call_idx).is_some_and(|start| start < events.len())
}

// ---------------------------------------------------------------------------
// Proof shape (algebraic — mirrors `emit_body_rec`, no Lean text heuristics)
// ---------------------------------------------------------------------------

/// Proof-relevant structure of a spec statement, derived from lowered
/// [`SpecEvent`]s before emission.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct SpecStatementShape {
    /// Deepest stack of [`SpecEvent::WrappedCall`] bindings on the success
    /// path (each opens a `match` / escrow `okAnd`). Depth ≥ 2 ⇒ nested
    /// control flow that the simp ladder cannot discharge (LG-007b class A).
    pub max_route_depth: usize,
    /// `expect throw N` after a wrapped call — specialized error arm.
    pub has_throw_expect: bool,
    /// `expect effects` lowered to [`SpecEvent::ExpectEffectsUnmodelable`].
    pub has_unmodelable_effects: bool,
    /// The statement calls a route that rewrites a `HashMap` member behind a
    /// conditional (see [`branching_map_rewrite_routes`]). `simp` has to
    /// case-split the guard and normalize both map terms per call, which
    /// overflows the elaborator stack rather than the heartbeat budget —
    /// `maxRecDepth` is **not** recoverable, so the `first | … | sorry`
    /// fail-safe never fires and the whole file fails to compile.
    pub has_branching_map_rewrite: bool,
}

impl SpecStatementShape {
    pub(crate) fn from_events(events: &[SpecEvent], entity: &Entity) -> Self {
        let throw_targets = collect_throw_targets(events);
        let branching = branching_map_rewrite_routes(entity);
        Self {
            max_route_depth: route_depth_on_success_path(events, 0, &throw_targets),
            has_throw_expect: !throw_targets.is_empty(),
            has_unmodelable_effects: events
                .iter()
                .any(|e| matches!(e, SpecEvent::ExpectEffectsUnmodelable)),
            has_branching_map_rewrite: events.iter().any(|e| match e {
                SpecEvent::RawCall { route_name, .. }
                | SpecEvent::WrappedCall { route_name, .. } => {
                    branching.contains(route_name.as_str())
                }
                _ => false,
            }),
        }
    }

    /// Whether the statement should ship `:= by sorry` instead of the simp
    /// ladder (compile-safe under nested goals / throw arms).
    pub(crate) fn needs_sorry_stub(&self) -> bool {
        self.has_throw_expect
            || self.max_route_depth >= 2
            || self.has_unmodelable_effects
            || self.has_branching_map_rewrite
    }
}

/// Routes whose member transforms rewrite a `HashMap` member behind a
/// conditional.
///
/// A guarded map rewrite (`if to == old_del { m_votes } else { m_votes.update
/// (old_del, …).update(to, …) }`) is the one transform shape that makes the
/// reflection ladder abort the *build* instead of falling through to `sorry`:
/// `simp` case-splits the symbolic guard and normalizes a distinct
/// association-list term per branch, per call in the trace, and exhausts
/// `maxRecDepth` — a non-recoverable error `first` cannot catch. Raising
/// `maxRecDepth` is not an option either; the limit guards the native stack
/// and Lean aborts (SIGABRT) well before the goal closes.
///
/// Unguarded map updates (`m_votes.update(to, v + amount)`) and guarded
/// *scalar* transforms stay on the ladder: they normalize to a single term and
/// are bounded by `maxHeartbeats`, which the ladder recovers from.
pub(crate) fn branching_map_rewrite_routes(entity: &Entity) -> HashSet<&str> {
    let mut routes = HashSet::new();
    for member in &entity.members {
        if !is_map_type(&member.ty) {
            continue;
        }
        for transform in &member.transforms {
            if expr_has_conditional(&transform.body) {
                routes.insert(transform.route_name.as_str());
            }
        }
    }
    routes
}

fn is_map_type(ty: &crate::ast::Type) -> bool {
    matches!(ty, crate::ast::Type::Generic(name, _) if name == "HashMap" || name == "mapping")
}

fn expr_has_conditional(expr: &Expr) -> bool {
    if matches!(&expr.kind, ExprKind::If(..) | ExprKind::Match(..)) {
        return true;
    }
    let mut found = false;
    crate::analysis::route_facts::walk_expr_children(expr, &mut |child| {
        found = found || expr_has_conditional(child);
    });
    found
}

/// Walk the same control-flow spine as [`emit_body_rec`]: linear prefix, then
/// at most one [`SpecEvent::WrappedCall`] whose `.ok` arm continues at `i + 1`.
fn route_depth_on_success_path(
    events: &[SpecEvent],
    start: usize,
    throw_targets: &HashMap<usize, ThrowTarget>,
) -> usize {
    let mut i = skip_leading_success_expects(events, start);

    while i < events.len() {
        match &events[i] {
            SpecEvent::WrappedCall { .. } => break,
            SpecEvent::RawCall { .. } => {
                i += 1;
                i = skip_leading_success_expects(events, i);
            }
            SpecEvent::Let { .. }
            | SpecEvent::SetMsgCtx { .. }
            | SpecEvent::SetSysCtx { .. }
            | SpecEvent::PinMaps(_)
            | SpecEvent::ClearMsgValue
            | SpecEvent::InstallPeer { .. }
            | SpecEvent::RebindSubject { .. }
            | SpecEvent::ExpectEmit { .. }
            | SpecEvent::Comment(_) => {
                i += 1;
            }
            SpecEvent::ExpectThrow { .. } => {
                i += 1;
            }
            SpecEvent::ExpectState(_)
            | SpecEvent::ExpectReturn { .. }
            | SpecEvent::ExpectReturnTuple { .. }
            | SpecEvent::ExpectReturnLens { .. }
            | SpecEvent::ExpectPred { .. }
            | SpecEvent::ExpectTransfers { .. }
            | SpecEvent::ExpectEffectsUnmodelable
            | SpecEvent::ExpectEffects { .. } => {
                i = skip_leading_success_expects(events, i);
            }
        }
    }

    if i >= events.len() {
        return 0;
    }

    if throw_targets.contains_key(&i) {
        if has_throw_continuation(events, i) {
            let cont = index_after_throw_pair(events, i).unwrap_or(i + 1);
            return 1 + route_depth_on_success_path(events, cont, throw_targets);
        }
        return 1;
    }
    1 + route_depth_on_success_path(events, i + 1, throw_targets)
}

/// Success expects flushed before the next action — same grouping as
/// [`flush_success_expects`], without rendering.
fn skip_leading_success_expects(events: &[SpecEvent], start: usize) -> usize {
    let mut i = start;
    while i < events.len() && is_success_expect(&events[i]) {
        i += 1;
    }
    i
}

fn is_expect_event(ev: &SpecEvent) -> bool {
    matches!(
        ev,
        SpecEvent::ExpectState(_)
            | SpecEvent::ExpectThrow { .. }
            | SpecEvent::ExpectReturn { .. }
            | SpecEvent::ExpectReturnTuple { .. }
            | SpecEvent::ExpectReturnLens { .. }
            | SpecEvent::ExpectPred { .. }
            | SpecEvent::ExpectTransfers { .. }
            | SpecEvent::ExpectEffectsUnmodelable
            | SpecEvent::ExpectEffects { .. }
    )
}

fn is_success_expect(ev: &SpecEvent) -> bool {
    matches!(
        ev,
        SpecEvent::ExpectState(_)
            | SpecEvent::ExpectReturn { .. }
            | SpecEvent::ExpectReturnTuple { .. }
            | SpecEvent::ExpectReturnLens { .. }
            | SpecEvent::ExpectPred { .. }
            | SpecEvent::ExpectTransfers { .. }
            | SpecEvent::ExpectEffectsUnmodelable
            | SpecEvent::ExpectEffects { .. }
    )
}

// ---------------------------------------------------------------------------
// LG-F05: hoist `let` bindings referenced by `assume` preconditions
// ---------------------------------------------------------------------------

/// `let` bindings that must appear in the theorem prefix (before `→`
/// hypotheses), in dependency order.
pub(crate) struct HoistLetsForAssumes {
    /// Name, declared type, value and step index.
    pub prefix_lets: Vec<(String, Option<Type>, Expr, usize)>,
    pub hoisted_names: HashSet<String>,
}

/// Render a spec `let` RHS with optional declared type (TYPED-LIT-3).
pub(crate) fn gen_expr_for_spec_let(
    value: &Expr,
    ctx: &LeanExprCtx<'_>,
    decl_ty: Option<&Type>,
) -> String {
    let mut ec = ctx.dup();
    if let Some(ty) = decl_ty {
        ec.expected_bitvec_width = bitvec_width_of_type(ty, &ec.type_ctx);
        ec.expected_collection = collection_shape_of_type(ty, &ec.type_ctx);
    }
    gen_expr(value, &ec)
}

/// Collect identifier names referenced in `expr` (for dependency analysis).
fn expr_free_idents(expr: &Expr, out: &mut HashSet<String>) {
    match &expr.kind {
        ExprKind::Ident(name) => {
            out.insert(name.clone());
        }
        ExprKind::FnCall(name, args) => {
            out.insert(name.clone());
            for a in args {
                expr_free_idents(a, out);
            }
        }
        ExprKind::BinOp(l, _, r) | ExprKind::Range(l, r) => {
            expr_free_idents(l, out);
            expr_free_idents(r, out);
        }
        ExprKind::UnaryOp(_, e)
        | ExprKind::FieldAccess(e, _)
        | ExprKind::Cast(e, _)
        | ExprKind::Some(e)
        | ExprKind::Closure(_, e) => {
            expr_free_idents(e, out);
        }
        ExprKind::Index(e, idx) => {
            expr_free_idents(e, out);
            expr_free_idents(idx, out);
        }
        ExprKind::MethodCall(e, _, args) => {
            expr_free_idents(e, out);
            for a in args {
                expr_free_idents(a, out);
            }
        }
        ExprKind::If(cond, t, e) => {
            expr_free_idents(cond, out);
            expr_free_idents(t, out);
            if let Some(el) = e {
                expr_free_idents(el, out);
            }
        }
        ExprKind::Let(_, val, body) | ExprKind::For(_, val, body) => {
            expr_free_idents(val, out);
            expr_free_idents(body, out);
        }
        ExprKind::Block(stmts) | ExprKind::ArrayLit(stmts) | ExprKind::Tuple(stmts) => {
            for s in stmts {
                expr_free_idents(s, out);
            }
        }
        ExprKind::RecordConstruct(_, fields) => {
            for (_, v) in fields {
                expr_free_idents(v, out);
            }
        }
        ExprKind::RecordUpdate(base, fields) => {
            expr_free_idents(base, out);
            for (_, v) in fields {
                expr_free_idents(v, out);
            }
        }
        ExprKind::Match(subject, arms) => {
            expr_free_idents(subject, out);
            for arm in arms {
                expr_free_idents(&arm.body, out);
            }
        }
        ExprKind::MacroRef(_, args) | ExprKind::EnumVariantWithData(_, _, args) => {
            for a in args {
                expr_free_idents(a, out);
            }
        }
        ExprKind::NamespacedCall { args, .. } => {
            for a in args {
                expr_free_idents(a, out);
            }
        }
        ExprKind::AddressOf { args, with_params, .. } => {
            for a in args {
                expr_free_idents(a, out);
            }
            for (_, v) in with_params {
                expr_free_idents(v, out);
            }
        }
        ExprKind::Encode { value, .. } => {
            expr_free_idents(value, out);
        }
        ExprKind::BoolLiteral(_)
        | ExprKind::IntLiteral(_)
       
        | ExprKind::StringLiteral(_)
       
        | ExprKind::BytesLiteral(_)
        | ExprKind::EmptyCollection
        | ExprKind::MsgField(_)
        | ExprKind::SysField(_)
        | ExprKind::TraceField(_)
        | ExprKind::None
        | ExprKind::EnumVariant(_, _) => {}
        ExprKind::TemporalRef(name) => {
            out.insert(name.clone());
        }
        ExprKind::TraceCall { route, .. } => {
            out.insert(route.clone());
        }
    }
}

/// Comment standing in for an expectation whose call was dropped.
pub(crate) fn stale_result_comment(kind: &str) -> SpecEvent {
    SpecEvent::Comment(format!(
        "WARNING: `{kind}` dropped with the cross-contract call it asserts on \
         — `_result` still holds the previous call's value",
    ))
}

/// Comment standing in for a step that references an undeclared deploy binding.
pub(crate) fn dropped_step_comment(kind: &str, detail: &str) -> SpecEvent {
    SpecEvent::Comment(format!("WARNING: `{kind}` dropped — {detail}",))
}

/// Property `assume` steps become `→` hypotheses **before** the goal body.
/// Any `let` referenced (directly or through other `let`s) by an `assume`
/// must be hoisted into the prefix first, in topological order so each
/// binding appears after its dependencies. `also` names further `let`s to hoist.
pub(crate) fn hoist_lets_for_assume_hypotheses(steps: &[TestStep], also: &[String]) -> HoistLetsForAssumes {
    // A `msg::value` read depends on the value pending at the read.
    let idents_at = |at: usize, expr: &Expr| {
        let mut refs = HashSet::new();
        if crate::codegen::lean::use_predictable_profile() {
            expr_free_idents(expr, &mut refs);
        } else {
            for e in crate::platform_throw::with_pending_values(steps, at, expr) {
                expr_free_idents(e, &mut refs);
            }
        }
        refs
    };
    let mut let_bindings: Vec<(String, Option<Type>, Expr)> = Vec::new();
    let mut let_map: HashMap<String, (Option<Type>, Expr, usize)> = HashMap::new();
    for (at, step) in steps.iter().enumerate() {
        if let TestStep::Let { name, ty, value } = step {
            let_bindings.push((name.clone(), ty.clone(), value.clone()));
            let_map.insert(name.clone(), (ty.clone(), value.clone(), at));
        }
    }
    let let_names: HashSet<String> = let_map.keys().cloned().collect();
    if let_names.is_empty() {
        return HoistLetsForAssumes {
            prefix_lets: Vec::new(),
            hoisted_names: HashSet::new(),
        };
    }

    let mut needed: HashSet<String> = also.iter().filter(|n| let_names.contains(*n)).cloned().collect();
    for (at, step) in steps.iter().enumerate() {
        if let TestStep::Assume { cond } = step {
            let mut refs = idents_at(at, cond);
            refs.retain(|n| let_names.contains(n));
            needed.extend(refs);
        }
    }

    let mut changed = true;
    while changed {
        changed = false;
        for name in needed.clone() {
            if let Some((_, value, at)) = let_map.get(&name) {
                let mut deps = idents_at(*at, value);
                deps.retain(|d| let_names.contains(d));
                for dep in deps {
                    if needed.insert(dep) {
                        changed = true;
                    }
                }
            }
        }
    }

    if needed.is_empty() {
        return HoistLetsForAssumes {
            prefix_lets: Vec::new(),
            hoisted_names: HashSet::new(),
        };
    }

    let needed_vec: Vec<String> = let_bindings
        .iter()
        .map(|(n, _, _)| n.clone())
        .filter(|n| needed.contains(n))
        .collect();
    let index_of: HashMap<String, usize> = needed_vec
        .iter()
        .enumerate()
        .map(|(i, n)| (n.clone(), i))
        .collect();

    let order = dfs_topo(needed_vec.len(), |i| {
        let name = &needed_vec[i];
        let mut deps = HashSet::new();
        if let Some((_, value, at)) = let_map.get(name) {
            deps = idents_at(*at, value);
        }
        deps.retain(|d| needed.contains(d) && d != name);
        deps.iter()
            .filter_map(|d| index_of.get(d).copied())
            .collect()
    });

    let prefix_lets: Vec<(String, Option<Type>, Expr, usize)> = order
        .iter()
        .map(|&i| {
            let n = &needed_vec[i];
            let (ty, value, at) = let_map[n].clone();
            (n.clone(), ty, value, at)
        })
        .collect();

    HoistLetsForAssumes {
        prefix_lets,
        hoisted_names: needed,
    }
}

/// Filter property body steps after hoisting: drop `assume` (→ hypotheses)
/// and `let` bindings already emitted in the prefix.
pub(crate) fn filter_property_body_after_hoist(
    steps: &[TestStep],
    hoisted: &HashSet<String>,
) -> Vec<TestStep> {
    steps
        .iter()
        .filter(|step| match step {
            TestStep::Assume { .. } => false,
            TestStep::Let { name, .. } => !hoisted.contains(name),
            _ => true,
        })
        .cloned()
        .collect()
}

pub(crate) fn emit_prefix_let_bindings(
    out: &mut String,
    indent: usize,
    lets: &[(String, Option<Type>, Expr, usize)],
    body: &[TestStep],
    pinned: bool,
    ctx: &LeanExprCtx,
) {
    for (name, ty, value, at) in lets {
        push_indent(out, indent);
        out.push_str(&format!(
            "let {} := {}\n",
            super::super::core::types::lean_safe_ident(name),
            at_pending_value(body, *at, pinned, value, gen_expr_for_spec_let(value, ctx, ty.as_ref()), ctx),
        ));
    }
}

// ---------------------------------------------------------------------------
// Body emission
// ---------------------------------------------------------------------------

pub(crate) fn emit_body(
    events: &[SpecEvent],
    start: usize,
    throw_targets: &HashMap<usize, ThrowTarget>,
    indent: usize,
    ctx: &SpecStepCtx<'_>,
    out: &mut String,
) {
    let mut state = EmitState::new();
    emit_body_rec(events, start, throw_targets, indent, ctx, &mut state, out);
}

fn emit_body_rec(
    events: &[SpecEvent],
    start: usize,
    throw_targets: &HashMap<usize, ThrowTarget>,
    indent: usize,
    ctx: &SpecStepCtx<'_>,
    state: &mut EmitState,
    out: &mut String,
) {
    // Expects at the start of a wrapped-call continuation belong to that call.
    let mut i = flush_success_expects(events, start, indent, ctx, state, out);

    while i < events.len() {
        match &events[i] {
            SpecEvent::WrappedCall { .. } => break,
            SpecEvent::InstallPeer {
                peer_entity,
                inst_var,
                args,
                init_state,
            } => {
                emit_install_peer(
                    ctx,
                    peer_entity,
                    inst_var,
                    args,
                    init_state,
                    indent,
                    out,
                );
                if !deploy_leaves_value(ctx.program, peer_entity) {
                    state.pending_msg_value = None;
                }
                i += 1;
            }
            SpecEvent::RebindSubject { inst_var } => {
                push_indent(out, indent);
                out.push_str(&format!("let inst := {}\n", inst_var));
                i += 1;
            }
            SpecEvent::ExpectEmit { event_name, args } => {
                if ctx.profile.predictable {
                    state.pending_expect_emits.clear();
                    state.pending_expect_emits.push((event_name.clone(), args.clone()));
                } else {
                    bind_expect_emit(ctx, state, event_name, args, indent, out);
                }
                i += 1;
            }
            SpecEvent::RawCall {
                route_name,
                args,
                is_view,
                callee_entity,
                callee_inst,
            } => {
                mark_calls(events, i, state, indent, out);
                mark_events(ctx, state, indent, out);
                emit_raw_call(
                    ctx,
                    state,
                    route_name,
                    args,
                    *is_view,
                    callee_entity.as_deref(),
                    callee_inst.as_deref(),
                    indent,
                    out,
                );
                i += 1;
                i = flush_success_expects(events, i, indent, ctx, state, out);
            }
            SpecEvent::Let { name, ty, value } => {
                push_indent(out, indent);
                let ec = ctx.expr_ctx();
                out.push_str(&format!(
                    "let {} := {}\n",
                    super::super::core::types::lean_safe_ident(name),
                    gen_expr_for_spec_let(value, &ec, ty.as_ref()),
                ));
                i += 1;
            }
            SpecEvent::SetMsgCtx { fields, bind_value } => {
                let ec = ctx.expr_ctx();
                let mut sticky: Vec<(String, Expr)> = Vec::new();
                for (name, expr) in fields {
                    if name == "value" && !bind_value {
                        state.pending_msg_value = Some(super::spec_frame::print_context_field(expr, &ec, "Cambrian.U256"));
                    } else {
                        sticky.push((name.clone(), expr.clone()));
                    }
                }
                if !sticky.is_empty() {
                    push_indent(out, indent);
                    out.push_str(&format_ctx_update_inline(ctx, "ctx", &sticky, state.origin_pinned));
                    out.push('\n');
                }
                // The message was created at the block time in the EVM domain
                // (P9): a pinned message time moves the block clock too.
                let clock: Vec<(String, Expr)> = sticky
                    .iter()
                    .filter(|(n, _)| n == "timestamp")
                    .map(|(_, e)| ("timestamp".to_string(), e.clone()))
                    .collect();
                let upd = format_block_update_inline(ctx, &clock);
                if !upd.is_empty() {
                    push_indent(out, indent);
                    out.push_str(&upd);
                    out.push('\n');
                }
                i += 1;
            }
            SpecEvent::ClearMsgValue => {
                push_indent(out, indent);
                out.push_str("let ctx := { ctx with value := 0#256 }\n");
                i += 1;
            }
            SpecEvent::SetSysCtx { fields } => {
                // `sys::origin` is the transaction origin, carried by the message.
                let (origin, block): (Vec<_>, Vec<_>) = fields.iter().cloned().partition(|(n, _)| n == "origin");
                if !origin.is_empty() {
                    state.origin_pinned = true;
                    push_indent(out, indent);
                    out.push_str(&format_ctx_update_inline(ctx, "ctx", &origin, true));
                    out.push('\n');
                }
                let upd = format_block_update_inline(ctx, &block);
                if !upd.is_empty() {
                    push_indent(out, indent);
                    out.push_str(&upd);
                    out.push('\n');
                }
                i += 1;
            }
            SpecEvent::PinMaps(line) => {
                push_indent(out, indent);
                out.push_str(line);
                out.push('\n');
                i += 1;
            }
            SpecEvent::Comment(text) => {
                push_indent(out, indent);
                out.push_str("-- ");
                out.push_str(text);
                out.push('\n');
                i += 1;
            }
            SpecEvent::ExpectThrow { .. } => {
                // Consumed only via throw-target wrapping; skip past.
                i += 1;
            }
            SpecEvent::ExpectState(_)
            | SpecEvent::ExpectReturn { .. }
            | SpecEvent::ExpectReturnTuple { .. }
            | SpecEvent::ExpectReturnLens { .. }
            | SpecEvent::ExpectPred { .. }
            | SpecEvent::ExpectTransfers { .. }
            | SpecEvent::ExpectEffectsUnmodelable
            | SpecEvent::ExpectEffects { .. } => {
                // Orphan success expects (no preceding call in this segment).
                i = flush_success_expects(events, i, indent, ctx, state, out);
            }
        }
    }

    if i < events.len() {
        let (route_name, args, is_view, callee_entity, callee_inst, entry_guard) = match &events[i] {
            SpecEvent::WrappedCall {
                route_name,
                args,
                is_view,
                callee_entity,
                callee_inst,
                entry_guard,
            } => (
                route_name.clone(),
                args.clone(),
                *is_view,
                callee_entity.clone(),
                callee_inst.clone(),
                *entry_guard,
            ),
            _ => unreachable!(),
        };
        let throw_code = throw_targets.get(&i);
        let is_throw_target = throw_code.is_some();
        mark_calls(events, i, state, indent, out);
        mark_events(ctx, state, indent, out);
        let ctx_var = bind_one_shot_msg_ctx(state, indent, out);
        let route_call = format_route_call(
            ctx,
            &route_name,
            &args,
            callee_entity.as_deref(),
            callee_inst.as_deref(),
            &ctx_var,
        );
        let route_call = entry_guard.wrap(&ctx_var, route_call);

        if ctx.profile.predictable {
            if let Some(target) = throw_code {
                let ThrowTarget::Code(code) = target else {
                    panic!("T42: the predictable profile has no typed failure codes");
                };
                if has_throw_continuation(events, i) {
                    let cont = index_after_throw_pair(events, i).unwrap_or(i + 1);
                    push_indent(out, indent);
                    out.push_str("(\n");
                    push_indent(out, indent + 1);
                    out.push_str(&format!(
                        "Cambrian.RouteResult.errCodeIs ({}) {}",
                        route_call, code,
                    ));
                    push_indent(out, indent + 1);
                    out.push_str("&&\n");
                    push_indent(out, indent + 1);
                    out.push_str("(\n");
                    emit_body_rec(events, cont, throw_targets, indent + 2, ctx, state, out);
                    if out.ends_with('\n') {
                        out.pop();
                    }
                    push_indent(out, indent + 1);
                    out.push_str(")\n");
                    push_indent(out, indent);
                    out.push_str(")\n");
                } else {
                    push_indent(out, indent);
                    out.push_str(&format!(
                        "Cambrian.RouteResult.errCodeIs ({}) {}\n",
                        route_call, code,
                    ));
                }
                return;
            }
            push_indent(out, indent);
            let binder = if is_view { "pair" } else { "w" };
            out.push_str(&format!(
                "Cambrian.RouteResult.okAnd ({}) (fun {} =>\n",
                route_call, binder,
            ));
            if is_view {
                let rname =
                    state.alloc_result(route_return_ty(ctx, &route_name, callee_entity.as_deref()));
                push_indent(out, indent + 1);
                out.push_str("let w := pair.fst\n");
                push_indent(out, indent + 1);
                out.push_str(&format!("let {} := pair.snd\n", rname));
            }
            emit_body_rec(events, i + 1, throw_targets, indent + 1, ctx, state, out);
            if out.ends_with('\n') {
                out.pop();
            }
            out.push_str(")\n");
            return;
        }

        push_indent(out, indent);
        out.push_str(&format!("match {} with\n", route_call));

        push_indent(out, indent);
        if let Some(target) = throw_code {
            let n_name = state.alloc_throw_arm();
            out.push_str(&format!("| .error {} =>\n", n_name));
            // A reverted call appends no events: an `expect emit` written
            // for it fails, as Foundry's `expectEmit` does.
            if state.call_emits.take().is_some() {
                state.emits_by_log = false;
                state.expect_names.push("False".to_string());
            }
            push_indent(out, indent + 1);
            let expected = expected_throw_code(target, callee_entity.as_deref(), ctx);
            if has_throw_continuation(events, i) {
                let cont = index_after_throw_pair(events, i).unwrap_or(i + 1);
                // Expectations and their continuation are propositions, including
                // event equality, which need not have a Decidable instance.
                out.push_str(&format!("({} = {}) ∧ (\n", n_name, expected));
                emit_body_rec(events, cont, throw_targets, indent + 2, ctx, state, out);
                if out.ends_with('\n') {
                    out.pop();
                }
                push_indent(out, indent + 1);
                out.push_str(")\n");
            } else {
                // A final expected throw is a leaf: the expectations flushed
                // before it are part of the goal, as at the success leaf.
                let mut pieces = state.expect_names.clone();
                pieces.push(format!("{} = {}", n_name, expected));
                out.push_str(&conjoin_props(&pieces));
                out.push('\n');
            }
        } else {
            out.push_str("| .error _ => False\n");
        }

        push_indent(out, indent);
        if is_view {
            let rname =
                state.alloc_result(route_return_ty(ctx, &route_name, callee_entity.as_deref()));
            out.push_str("| .ok pair =>\n");
            push_indent(out, indent + 1);
            if is_throw_target {
                out.push_str("False\n");
            } else {
                push_indent(out, indent + 1);
                out.push_str("let w := pair.fst\n");
                push_indent(out, indent + 1);
                out.push_str(&format!("let {} := pair.snd\n", rname));
                emit_body_rec(events, i + 1, throw_targets, indent + 1, ctx, state, out);
            }
        } else {
            out.push_str("| .ok w =>\n");
            push_indent(out, indent + 1);
            if is_throw_target {
                out.push_str("False\n");
            } else {
                emit_body_rec(events, i + 1, throw_targets, indent + 1, ctx, state, out);
            }
        }
        return;
    }

    // Leaf: conjoin all flushed expect binders.
    let goal = conjoin_props(&state.expect_names);
    push_indent(out, indent);
    out.push_str(&goal);
    out.push('\n');
}

/// Consume a contiguous run of success `expect *` events starting at `start`,
/// emitting `let __eK := <prop>` for each. Skips `expect throw` (handled by
/// throw-target wrapping). Returns the index after the consumed run.
fn flush_success_expects(
    events: &[SpecEvent],
    start: usize,
    indent: usize,
    ctx: &SpecStepCtx<'_>,
    state: &mut EmitState,
    out: &mut String,
) -> usize {
    flush_pending_expect_emit(ctx, state, indent, out);
    let mut i = start;
    while i < events.len() && is_expect_event(&events[i]) {
        if matches!(&events[i], SpecEvent::ExpectThrow { .. }) {
            // Throw is handled by the wrapped-call wrapper; stop the group.
            break;
        }
        if !is_success_expect(&events[i]) {
            break;
        }
        let prop = render_expect_prop(&events[i], ctx, state);
        let ename = state.alloc_expect();
        push_indent(out, indent);
        out.push_str(&format!("let {} := {}\n", ename, prop));
        i += 1;
    }
    i
}

/// The `ThrowCode` an `expect throw` / `expect panic` compares the failure to.
fn expected_throw_code(target: &ThrowTarget, callee_entity: Option<&str>, ctx: &SpecStepCtx<'_>) -> String {
    let ec = ctx.expr_ctx();
    match target {
        ThrowTarget::Code(code) => format!("Cambrian.ThrowCode.ofNat {code}"),
        ThrowTarget::Panic(code) => match &code.kind {
            ExprKind::IntLiteral(n) => format!("Cambrian.ThrowCode.panic {n}"),
            _ if ec.type_ctx.use_nat_numerics => format!("Cambrian.ThrowCode.panic ({})", gen_expr(code, &ec)),
            _ => format!("Cambrian.ThrowCode.panic ({}).toNat", gen_expr(code, &ec)),
        },
        ThrowTarget::Custom { name, args } => {
            let entity = callee_entity
                .and_then(|n| ctx.program.entities.iter().find(|e| e.name == n))
                .unwrap_or(ctx.entity);
            super::super::core::error::custom_error_term(name, args, entity, &ec)
        }
    }
}

fn render_expect_prop(ev: &SpecEvent, ctx: &SpecStepCtx<'_>, state: &EmitState) -> String {
    let ec = ctx.expr_ctx();
    let result = state.current_result.as_deref().unwrap_or("_result");
    match ev {
        SpecEvent::ExpectReturn { value } => {
            format!("{} = {}", result, gen_expr(value, &ec))
        }
        SpecEvent::ExpectReturnTuple { values } => {
            let parts: Vec<String> = values.iter().map(|v| gen_expr(v, &ec)).collect();
            let tup = if parts.len() == 1 {
                parts[0].clone()
            } else {
                format!("({})", parts.join(", "))
            };
            format!("{} = {}", result, tup)
        }
        SpecEvent::ExpectReturnLens { path, value } => {
            let lhs = render_lens(result, state.current_result_ty.clone(), path, &ec, ctx);
            format!("{} = {}", lhs, gen_expr(value, &ec))
        }
        SpecEvent::ExpectPred { cond } => {
            let mut cond = cond.clone();
            let mut ec = ec;
            if crate::ast::expr_mentions_ident(&cond, crate::ast::EXPECT_RESULT_NAME) {
                let binder = state
                    .current_result
                    .clone()
                    .unwrap_or_else(|| "_result".to_string());
                crate::ast::rename_ident(&mut cond, crate::ast::EXPECT_RESULT_NAME, &binder);
                ec.lets.insert(binder);
            }
            super::spec_frame::prop_term(&cond, &ec)
        }
        SpecEvent::ExpectState(fields) => {
            let state_root = spec_state_var(ctx.entity);
            let pieces: Vec<String> = fields
                .iter()
                .map(|(path, expr)| {
                    let lhs = match path.split_first() {
                        Some((PathSegment::Field(m), rest)) => {
                            match ctx.entity.members.iter().find(|x| &x.name == m) {
                                Some(member) => render_lens(
                                    &format!("({}).{}", state_root, m),
                                    Some(member.ty.clone()),
                                    &rest.to_vec(),
                                    &ec,
                                    ctx,
                                ),
                                None => render_lens(&state_root, None, path, &ec, ctx),
                            }
                        }
                        _ => render_lens(&state_root, None, path, &ec, ctx),
                    };
                    let rhs = gen_expr(expr, &ec);
                    format!("{} = {}", lhs, rhs)
                })
                .collect();
            conjoin_props(&pieces)
        }
        SpecEvent::ExpectTransfers { dests } => {
            // PM-005: raw `~> dest` effects — assert each destination's
            // post-balance is at least the inbound `ctx.value` transferred
            // from the entity (when value is 0 this is still a real Prop
            // binder, not the vacuous leaf `True`).
            let pieces: Vec<String> = dests
                .iter()
                .map(|dest| {
                    let d = gen_expr(dest, &ec);
                    format!("(Cambrian.WorldState.balanceOf w ({})) ≥ ctx.value", d)
                })
                .collect();
            conjoin_props(&pieces)
        }
        SpecEvent::ExpectEffectsUnmodelable => {
            // Non-empty effects with no Lean model — fail-loud, not vacuous.
            "False".to_string()
        }
        SpecEvent::ExpectEffects { elements } => render_effects(elements, &ec, ctx, state),
        _ => "True".to_string(),
    }
}

fn route_return_ty(
    ctx: &SpecStepCtx<'_>,
    route_name: &str,
    callee_entity: Option<&str>,
) -> Option<Type> {
    resolve_callee_entity(ctx.program, ctx.entity, callee_entity)
        .routes
        .iter()
        .find(|r| r.name == route_name)
        .and_then(|r| r.return_type.clone())
}

fn lens_unfold(ty: &Type, ctx: &SpecStepCtx<'_>) -> Type {
    let mut cur = ty.clone();
    for _ in 0..32 {
        let Type::Simple(name) = &cur else { break };
        match ctx
            .entity
            .type_aliases
            .iter()
            .chain(ctx.program.type_aliases.iter())
            .find(|a| &a.name == name)
        {
            Some(a) => cur = a.ty.clone(),
            None => break,
        }
    }
    cur
}

fn lens_field_ty(ty: &Type, field: &str, ctx: &SpecStepCtx<'_>) -> Option<Type> {
    let Type::Simple(name) = ty else { return None };
    ctx.entity
        .records
        .iter()
        .chain(ctx.program.records.iter())
        .find(|r| &r.name == name)
        .and_then(|r| r.fields.iter().find(|f| f.name == field))
        .map(|f| f.ty.clone())
}

/// Lower an `expect return` / `expect state` lens. `root_ty` is the type of
/// `root` when known; it selects the projection for each segment (`List`
/// vs `AddressMap` indexing, `.len` on a `List`, the last slot of a
/// right-nested tuple).
fn render_lens(
    root: &str,
    root_ty: Option<Type>,
    path: &FieldPath,
    ec: &LeanExprCtx<'_>,
    ctx: &SpecStepCtx<'_>,
) -> String {
    let mut acc = root.to_string();
    let mut cur = root_ty.map(|t| lens_unfold(&t, ctx));
    for seg in path {
        let next = match (seg, &cur) {
            (PathSegment::Field(name), Some(Type::Generic(g, _))) if name == "len" && g == "Vec" => {
                let ascription = if ec.type_ctx.use_nat_numerics {
                    "Nat"
                } else {
                    "Cambrian.U256"
                };
                acc = format!("(({}).length : {})", acc, ascription);
                None
            }
            (PathSegment::Field(name), ty) => {
                acc = format!("({}).{}", acc, name);
                ty.as_ref().and_then(|t| lens_field_ty(t, name, ctx))
            }
            (PathSegment::TupleIndex(0), ty) => {
                acc = format!("({}).fst", acc);
                match ty {
                    Some(Type::Tuple(items)) => items.first().cloned(),
                    _ => None,
                }
            }
            (PathSegment::TupleIndex(n), ty) => {
                for _ in 0..*n - 1 {
                    acc = format!("({}).snd", acc);
                }
                let items = match ty {
                    Some(Type::Tuple(items)) => Some(items),
                    _ => None,
                };
                if items.is_some_and(|items| *n + 1 == items.len()) {
                    acc = format!("({}).snd", acc);
                } else {
                    acc = format!("({}).snd.fst", acc);
                }
                items.and_then(|items| items.get(*n).cloned())
            }
            (PathSegment::Index(key), Some(Type::Generic(g, ps))) if g == "Vec" && ps.len() == 1 => {
                let idx = match &key.kind {
                    ExprKind::IntLiteral(_) => gen_expr(key, ec),
                    _ if ec.type_ctx.use_nat_numerics => format!("({})", gen_expr(key, ec)),
                    _ => format!("({}).toNat", gen_expr(key, ec)),
                };
                acc = format!("(List.getD ({}) {} default)", acc, idx);
                Some(ps[0].clone())
            }
            (PathSegment::Index(key), ty) => {
                let k = gen_expr(key, ec);
                acc = format!("(Cambrian.AddressMap.lookup {} {} |>.get!)", acc, k);
                match ty {
                    Some(Type::Generic(g, ps)) if g == "HashMap" && ps.len() == 2 => {
                        Some(ps[1].clone())
                    }
                    _ => None,
                }
            }
        };
        cur = next.map(|t| lens_unfold(&t, ctx));
    }
    acc
}

fn flush_pending_expect_emit(
    ctx: &SpecStepCtx<'_>,
    state: &mut EmitState,
    indent: usize,
    out: &mut String,
) {
    if ctx.profile.predictable {
        if let Some((event_name, args)) = state.pending_expect_emits.pop() {
            let prop = render_expect_emit_prop(ctx.entity, &event_name, &args, ctx);
            let ename = state.alloc_expect();
            push_indent(out, indent);
            out.push_str(&format!("let {} := {}\n", ename, prop));
        }
        return;
    }
    if let Some((mark, emits)) = state.call_emits.take() {
        let payloads: Option<Vec<String>> = emits.into_iter().collect();
        let prop = match payloads {
            Some(p) if std::mem::take(&mut state.emits_by_log) => format!(
                "List.Sublist [{}] ((w.events.drop {}).map Cambrian.Generated.Event.canon)",
                p.join(", "),
                mark
            ),
            Some(p) => format!("List.Sublist [{}] (w.events.drop {})", p.join(", "), mark),
            None => "False".to_string(),
        };
        let ename = state.alloc_expect();
        push_indent(out, indent);
        out.push_str(&format!("let {} := {}\n", ename, prop));
    }
}

/// Before a route call: the `expect emit`s written ahead of it belong to it.
/// Record the event-log length so they match only the events it appends.
fn mark_events(ctx: &SpecStepCtx<'_>, state: &mut EmitState, indent: usize, out: &mut String) {
    if ctx.profile.predictable {
        return;
    }
    state.call_emits = None;
    if state.pending_emit_binders.is_empty() {
        return;
    }
    let name = format!("events_{}", state.events_idx);
    state.events_idx += 1;
    push_indent(out, indent);
    out.push_str(&format!("let {name} := w.events.length\n"));
    state.call_emits = Some((name, std::mem::take(&mut state.pending_emit_binders)));
}

/// Default profile: evaluate an `expect emit`'s event where it is written,
/// with the world, subject and context in force there. Foundry evaluates the
/// `emit` arguments before the call, so a member read sees the pre-call state.
fn bind_expect_emit(
    ctx: &SpecStepCtx<'_>,
    state: &mut EmitState,
    event_name: &str,
    args: &[Expr],
    indent: usize,
    out: &mut String,
) {
    let binder = expect_emit_payload(ctx.entity, event_name, args, ctx).map(|payload| {
        let name = format!("__ev{}", state.emit_binder_idx);
        state.emit_binder_idx += 1;
        push_indent(out, indent);
        if super::world::event_log_is_shared(ctx.program, ctx.entity, event_name) {
            state.emits_by_log = true;
            out.push_str(&format!("let {name} := Cambrian.Generated.Event.canon {payload}\n"));
        } else {
            out.push_str(&format!("let {name} := {payload}\n"));
        }
        name
    });
    state.pending_emit_binders.push(binder);
}

/// The `Event` term an `expect emit` names, or `None` for an unknown event.
fn expect_emit_payload(owner: &Entity, event_name: &str, args: &[Expr], ctx: &SpecStepCtx<'_>) -> Option<String> {
    let ec = ctx.expr_ctx();
    let ctor = resolve_event_ctor(ctx.program, owner, event_name)?;
    let arg_terms: Vec<String> = args.iter().map(|a| gen_expr(a, &ec)).collect();
    Some(if arg_terms.is_empty() {
        format!("Cambrian.Generated.Event.{}", ctor)
    } else {
        format!("(Cambrian.Generated.Event.{} {})", ctor, arg_terms.join(" "))
    })
}

/// The frozen predictable profile's `expect emit`: the last event of the log.
fn render_expect_emit_prop(
    owner: &Entity,
    event_name: &str,
    args: &[Expr],
    ctx: &SpecStepCtx<'_>,
) -> String {
    let Some(payload) = expect_emit_payload(owner, event_name, args, ctx) else {
        return "False".to_string();
    };
    format!(
        "match w.events.getLast? with | some e => e = {} | none => False",
        payload
    )
}

fn emit_install_peer(
    ctx: &SpecStepCtx<'_>,
    peer_entity: &str,
    inst_var: &str,
    _args: &[Expr],
    init_state: &[(String, Expr)],
    indent: usize,
    out: &mut String,
) {
    let peer = ctx
        .program
        .entities
        .iter()
        .find(|e| e.name == peer_entity)
        .expect("InstallPeer: unknown entity");
    let init_ctx = LeanExprCtx::for_spec(
        ctx.program,
        peer,
        spec_state_var(peer),
        HashSet::new(),
        HashSet::new(),
        ctx.profile,
    )
    .with_deploy_bindings(ctx.deploy_bindings.clone());
    let world_ctx = LeanExprCtx::for_spec(
        ctx.program,
        peer,
        spec_state_var(peer),
        HashSet::new(),
        HashSet::new(),
        ctx.profile,
    )
    .with_world("w", inst_var)
    .with_deploy_bindings(ctx.deploy_bindings.clone());
    let inst_line = format_init_instance_named(peer, init_state, inst_var, &init_ctx);
    push_indent(out, indent);
    out.push_str(&inst_line);
    out.push('\n');
    out.push_str(&super::spec_addresses::premises(&peer.name, inst_var, &inst_line, indent));
    let state_val = state_expr_named(peer, init_state, inst_var, &world_ctx);
    push_indent(out, indent);
    out.push_str(&format!(
        "let w := Cambrian.Generated.World.with{} w {} ({})\n",
        peer.name,
        inst_var,
        state_val,
    ));
}

fn call_inst(
    _ctx: &SpecStepCtx<'_>,
    _callee_entity: Option<&str>,
    callee_inst: Option<&str>,
) -> String {
    callee_inst
        .map(|s| s.to_string())
        .unwrap_or_else(|| "inst".to_string())
}

fn format_route_call(
    ctx: &SpecStepCtx<'_>,
    route_name: &str,
    args: &[Expr],
    callee_entity: Option<&str>,
    callee_inst: Option<&str>,
    ctx_var: &str,
) -> String {
    let callee = resolve_callee_entity(ctx.program, ctx.entity, callee_entity);
    let inst = call_inst(ctx, callee_entity, callee_inst);
    let arg_str = lower_call_args(ctx, args);
    format!(
        "{}.Routes.{} {}w {} {}{}",
        callee.name,
        route_name,
        super::host::spec_host_arg(ctx.program, &callee.name, route_name),
        inst,
        ctx_var,
        space_prefixed(&arg_str),
    )
}

/// Binds `calls_N := w.calls.length` before the call at `i` when one of its
/// expectations is `expect effects`, which reads the entries appended after it.
fn mark_calls(events: &[SpecEvent], i: usize, state: &mut EmitState, indent: usize, out: &mut String) {
    let reads = events[i + 1..]
        .iter()
        .take_while(|e| is_expect_event(e) || matches!(e, SpecEvent::Comment(_)))
        .any(|e| matches!(e, SpecEvent::ExpectEffects { .. }));
    state.calls_mark = None;
    if reads {
        let name = format!("calls_{}", state.calls_idx);
        state.calls_idx += 1;
        push_indent(out, indent);
        out.push_str(&format!("let {name} := w.calls.length\n"));
        state.calls_mark = Some(name);
    }
}

/// `expect effects [...]` as a Prop over the ghost call log: the calls the
/// preceding route call made at its own message depth match the list (P9).
fn render_effects(elements: &[crate::ast::TestEffectElement], ec: &LeanExprCtx<'_>, ctx: &SpecStepCtx<'_>, state: &EmitState) -> String {
    use crate::analysis::send_target::{effect_message, EffectMessage};
    use crate::ast::{TestEffect, TestEffectElement};
    use super::world::{call_ctor_name, deploy_ctor_name};
    let term = |e: &Expr| {
        let t = super::spec_frame::print(e, ec).unwrap_or_else(|| gen_expr(e, ec));
        if needs_parens(&t) { format!("({t})") } else { t }
    };
    let kind = |ctor: String, args: &[Expr]| {
        let mut k = format!("Cambrian.Generated.Call.{ctor}");
        for a in args {
            k = format!("{k} {}", term(a));
        }
        if args.is_empty() { k } else { format!("({k})") }
    };
    let pats: Vec<String> = elements
        .iter()
        .map(|el| match el {
            TestEffectElement::Wildcard => "Cambrian.Effect.anyRun".to_string(),
            TestEffectElement::Effect(TestEffect::Send { message: None, dest, .. }) => {
                if !ctx.profile.predictable && super::world::send_effect_skips_deploys(ctx.program) {
                    return format!("Cambrian.Effect.call {} Cambrian.Generated.Call.isDeploy", term(dest));
                }
                format!("Cambrian.Effect.to {}", term(dest))
            }
            TestEffectElement::Effect(TestEffect::Send { message: Some(m), args, dest, .. }) => {
                let ctor = match effect_message(ctx.program, dest, m, args.len()) {
                    Ok(EffectMessage::Entity(e, r)) => call_ctor_name(&e.name, &r.name),
                    Ok(EffectMessage::Extern(x, r)) => call_ctor_name(&x.name, &r.name),
                    Err(why) => panic!("X02 refuses an unresolved `expect effects` message: {why}"),
                };
                format!("Cambrian.Effect.msg {} {}", term(dest), kind(ctor, args))
            }
            TestEffectElement::Effect(TestEffect::Deploy { entity, args, .. }) => {
                format!("Cambrian.Effect.deploy {}", kind(deploy_ctor_name(entity), args))
            }
            TestEffectElement::Effect(TestEffect::PlatformEffect { name, .. }) => {
                panic!("E11 refuses the TVM platform effect `{name}` on the EVM domain")
            }
        })
        .collect();
    let calls = match &state.calls_mark {
        Some(mark) => format!("(Cambrian.WorldState.directCalls w {mark} ctx.depth)"),
        None => "[]".to_string(),
    };
    format!("Cambrian.Effect.Matches [{}] {calls}", pats.join(", "))
}

fn bind_one_shot_msg_ctx(state: &mut EmitState, indent: usize, out: &mut String) -> String {
    if let Some(v) = state.pending_msg_value.take() {
        push_indent(out, indent);
        out.push_str(&format!("let ctx_call := {{ ctx with value := {} }}\n", v));
        "ctx_call".to_string()
    } else {
        "ctx".to_string()
    }
}

fn emit_raw_call(
    ctx: &SpecStepCtx<'_>,
    state: &mut EmitState,
    route_name: &str,
    args: &[Expr],
    is_view: bool,
    callee_entity: Option<&str>,
    callee_inst: Option<&str>,
    indent: usize,
    out: &mut String,
) {
    let ctx_var = bind_one_shot_msg_ctx(state, indent, out);
    if is_view {
        let rname = state.alloc_result(route_return_ty(ctx, route_name, callee_entity));
        push_indent(out, indent);
        out.push_str(&format!(
            "let w_view := {}\n",
            format_route_call(ctx, route_name, args, callee_entity, callee_inst, &ctx_var),
        ));
        push_indent(out, indent);
        out.push_str(&format!("let {} := w_view.snd\n", rname));
        push_indent(out, indent);
        out.push_str("let w := w_view.fst\n");
    } else {
        state.current_result = None;
        push_indent(out, indent);
        out.push_str(&format!(
            "let w := {}\n",
            format_route_call(ctx, route_name, args, callee_entity, callee_inst, &ctx_var),
        ));
    }
}

fn lower_call_args(
    ctx: &SpecStepCtx<'_>,
    args: &[Expr],
) -> String {
    // Arguments are evaluated by the specification subject, before entering
    // the callee. Only the route invocation changes the receiver.
    let ec = ctx.expr_ctx();
    args.iter()
        .map(|a| {
            let s = gen_expr(a, &ec);
            if needs_parens(&s) {
                format!("({})", s)
            } else {
                s
            }
        })
        .collect::<Vec<_>>()
        .join(" ")
}

fn needs_parens(s: &str) -> bool {
    let t = s.trim();
    if t.starts_with('(') && t.ends_with(')') {
        return false;
    }
    t.contains(' ')
}

fn space_prefixed(s: &str) -> String {
    if s.is_empty() {
        String::new()
    } else {
        format!(" {}", s)
    }
}

fn format_ctx_update_inline(ctx: &SpecStepCtx<'_>, var: &str, fields: &[(String, Expr)], origin_pinned: bool) -> String {
    let ec = ctx.expr_ctx();
    let updates: Vec<String> = fields
        .iter()
        .map(|(name, expr)| {
            let lean_field = remap_ctx_field(var, name);
            let ty = super::spec_frame::msg_field_lean_type(&lean_field);
            let term = super::spec_frame::print_context_field(expr, &ec, ty);
            // A top-level message comes from an externally owned account: its
            // sender is the transaction origin (P9, SL-22), unless the
            // specification pinned the origin.
            if lean_field == "sender" && !origin_pinned {
                format!("sender := {term}, origin := {term}")
            } else {
                format!("{} := {}", lean_field, term)
            }
        })
        .collect();
    format!("let {} := {{ {} with {} }}", var, var, updates.join(", "))
}

fn format_block_update_inline(ctx: &SpecStepCtx<'_>, fields: &[(String, Expr)]) -> String {
    let ec = ctx.expr_ctx();
    let updates: Vec<String> = fields
        .iter()
        .filter_map(|(name, expr)| {
            sys_block_field(name).map(|(bf, ty)| format!("{} := {}", bf, super::spec_frame::print_context_field(expr, &ec, ty)))
        })
        .collect();
    if updates.is_empty() {
        String::new()
    } else {
        format!(
            "let w := {{ w with block := {{ w.block with {} }} }}",
            updates.join(", ")
        )
    }
}

fn remap_ctx_field(var: &str, name: &str) -> String {
    match (var, name) {
        ("sys", "now") | ("sys", "timestamp") => "timestamp".to_string(),
        ("sys", "chainid" | "chain_id") => "chainId".to_string(),
        ("sys", "block_number" | "blocknumber" | "number" | "logicaltime") => "blockNumber".to_string(),
        _ => name.to_string(),
    }
}

#[cfg(test)]
mod shape_tests {
    use cambrian_core::U256;
    use super::*;

    fn raw(name: &str) -> SpecEvent {
        SpecEvent::RawCall {
            route_name: name.to_string(),
            args: vec![],
            is_view: false,
            callee_entity: None,
            callee_inst: None,
        }
    }

    fn wrapped(name: &str) -> SpecEvent {
        SpecEvent::WrappedCall {
            route_name: name.to_string(),
            args: vec![],
            is_view: false,
            callee_entity: None,
            callee_inst: None,
            entry_guard: EntryGuard::Off,
        }
    }

    fn span() -> crate::ast::Span {
        crate::ast::Span {
            start: 0,
            end: 0,
            file_id: 0,
        }
    }

    fn entity_with_members(members: Vec<crate::ast::Member>) -> Entity {
        Entity {
            name: "Token".to_string(),
            records: vec![],
            enums: vec![],
            type_aliases: vec![],
            constants: vec![],
            macros: vec![],
            routes: vec![],
            members,
            events: vec![],
            errors: vec![],
            span: span(),
        }
    }

    /// `<name>: <ty> { in <route>(…) => <body> }`
    fn member(name: &str, ty: crate::ast::Type, route: &str, body: Expr) -> crate::ast::Member {
        crate::ast::Member {
            name: name.to_string(),
            ty,
            is_identity: false,
            default_value: None,
            transforms: vec![crate::ast::MemberTransform {
                route_name: route.to_string(),
                params: vec![],
                body,
                phase: None,
                span: span(),
            }],
            span: span(),
        }
    }

    fn map_ty() -> crate::ast::Type {
        crate::ast::Type::Generic(
            "HashMap".to_string(),
            vec![
                crate::ast::Type::Simple("address".to_string()),
                crate::ast::Type::Simple("uint256".to_string()),
            ],
        )
    }

    /// `if <cond> { m } else { m.update(k, v) }` — nested one level down so the
    /// walker, not just the top-level match, has to find it.
    fn guarded_update() -> Expr {
        Expr::new(ExprKind::Block(vec![Expr::new(ExprKind::If(
            Box::new(Expr::new(ExprKind::BoolLiteral(true))),
            Box::new(Expr::new(ExprKind::Ident("m".to_string()))),
            Some(Box::new(Expr::new(ExprKind::MethodCall(
                Box::new(Expr::new(ExprKind::Ident("m".to_string()))),
                "update".to_string(),
                vec![Expr::new(ExprKind::IntLiteral(U256::from(0))), Expr::new(ExprKind::IntLiteral(U256::from(1)))],
            )))),
        ))]))
    }

    fn plain_update() -> Expr {
        Expr::new(ExprKind::MethodCall(
            Box::new(Expr::new(ExprKind::Ident("m".to_string()))),
            "update".to_string(),
            vec![Expr::new(ExprKind::IntLiteral(U256::from(0))), Expr::new(ExprKind::IntLiteral(U256::from(1)))],
        ))
    }

    fn bare(name: &str) -> Entity {
        let _ = name;
        entity_with_members(vec![])
    }

    #[test]
    fn shape_linear_raw_calls_use_ladder() {
        let events = vec![
            raw("mint"),
            raw("burn"),
            SpecEvent::ExpectState(vec![]),
        ];
        let shape = SpecStatementShape::from_events(&events, &bare("Token"));
        assert_eq!(shape.max_route_depth, 0);
        assert!(!shape.has_throw_expect);
        assert!(!shape.needs_sorry_stub());
    }

    #[test]
    fn shape_throw_expect_needs_sorry() {
        let events = vec![raw("ok"), wrapped("fail"), SpecEvent::ExpectThrow { target: ThrowTarget::Code(1) }];
        let shape = SpecStatementShape::from_events(&events, &bare("Token"));
        assert!(shape.has_throw_expect);
        assert_eq!(shape.max_route_depth, 1);
        assert!(shape.needs_sorry_stub());
    }

    #[test]
    fn shape_nested_wrapped_needs_sorry() {
        let events = vec![
            wrapped("a"),
            wrapped("b"),
            SpecEvent::ExpectState(vec![]),
        ];
        let shape = SpecStatementShape::from_events(&events, &bare("Token"));
        assert_eq!(shape.max_route_depth, 2);
        assert!(!shape.has_throw_expect);
        assert!(shape.needs_sorry_stub());
    }

    #[test]
    fn shape_unmodelable_effects_needs_sorry() {
        let events = vec![SpecEvent::ExpectEffectsUnmodelable];
        let shape = SpecStatementShape::from_events(&events, &bare("Token"));
        assert!(shape.has_unmodelable_effects);
        assert!(shape.needs_sorry_stub());
    }

    #[test]
    fn shape_guarded_map_rewrite_needs_sorry() {
        let entity = entity_with_members(vec![member(
            "m_votes",
            map_ty(),
            "delegate",
            guarded_update(),
        )]);
        assert_eq!(
            branching_map_rewrite_routes(&entity),
            HashSet::from(["delegate"]),
        );

        let events = vec![raw("delegate"), SpecEvent::ExpectState(vec![])];
        let shape = SpecStatementShape::from_events(&events, &entity);
        assert!(shape.has_branching_map_rewrite);
        assert_eq!(shape.max_route_depth, 0);
        assert!(shape.needs_sorry_stub());
    }

    #[test]
    fn shape_unguarded_map_rewrite_keeps_ladder() {
        let entity =
            entity_with_members(vec![member("m_votes", map_ty(), "mint", plain_update())]);
        assert!(branching_map_rewrite_routes(&entity).is_empty());

        let events = vec![raw("mint"), SpecEvent::ExpectState(vec![])];
        let shape = SpecStatementShape::from_events(&events, &entity);
        assert!(!shape.has_branching_map_rewrite);
        assert!(!shape.needs_sorry_stub());
    }

    /// A guarded *scalar* transform normalizes to one term and stays bounded by
    /// `maxHeartbeats`, which the ladder recovers from — no stub.
    #[test]
    fn shape_guarded_scalar_rewrite_keeps_ladder() {
        let entity = entity_with_members(vec![member(
            "m_total_supply",
            crate::ast::Type::Simple("uint256".to_string()),
            "settle",
            guarded_update(),
        )]);
        assert!(branching_map_rewrite_routes(&entity).is_empty());

        let events = vec![raw("settle"), SpecEvent::ExpectState(vec![])];
        let shape = SpecStatementShape::from_events(&events, &entity);
        assert!(!shape.needs_sorry_stub());
    }

    /// Only the routes actually called are consulted — an entity with a heavy
    /// route does not stub statements that never touch it.
    #[test]
    fn shape_uncalled_guarded_route_keeps_ladder() {
        let entity = entity_with_members(vec![member(
            "m_votes",
            map_ty(),
            "delegate",
            guarded_update(),
        )]);
        let events = vec![raw("constructor"), SpecEvent::ExpectState(vec![])];
        let shape = SpecStatementShape::from_events(&events, &entity);
        assert!(!shape.has_branching_map_rewrite);
        assert!(!shape.needs_sorry_stub());
    }
}
