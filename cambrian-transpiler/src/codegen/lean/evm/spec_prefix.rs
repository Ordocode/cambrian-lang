// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! Shared spec-theorem prefix: `let ctx` / `let inst` / `let w` in
//! dependency order.
//!
//! Tests, properties, and invariants all thread `(w, inst, ctx)` through
//! route calls. Binders are emitted before any fragment that might read
//! them so `assume msg::sender` / `init { m: sys::now }` cannot mention
//! an unbound identifier (T-LEAN-EX-010 / B-26 class).
//!
//! Shape:
//! ```text
//! ∀ …,
//!   let ctx  := seeded MsgCtx
//!   let inst := Identity          -- init exprs: no world_var
//!   let w    := World with state  -- init exprs: no world_var
//!   [let w   := block / balance overlay]
//!   (assume hyps) →
//!   body
//! ```

use std::collections::HashSet;

use crate::ast::{ContextSpec, Entity, Expr};

use super::super::core::emitter::push_indent;
use super::super::expr::{
    expr_needs_world, gen_expr, sys_balance_world_update, sys_block_field, LeanExprCtx,
};

/// Extra `∀` binders plus the `let ctx` / world-overlay lines.
pub(crate) struct CtxSetup {
    pub quant: Vec<(String, String)>,
    pub ctx_line: String,
    pub block_line: Option<String>,
    pub balance_line: Option<String>,
}

/// Allocate `desired`, then `desired_1`, … until unique in `used`.
pub(crate) fn alloc_unique(desired: &str, used: &mut HashSet<String>) -> String {
    let mut candidate = desired.to_string();
    let mut n = 0;
    while used.contains(&candidate) {
        n += 1;
        candidate = format!("{}_{}", desired, n);
    }
    used.insert(candidate.clone());
    candidate
}

/// Allocate `ctx_{desired}` (invariant naming; avoids colliding with
/// state-member binders).
pub(crate) fn alloc_ctx_var(desired: &str, used: &mut HashSet<String>) -> String {
    alloc_unique(&format!("ctx_{}", desired), used)
}

/// Build the initial `MsgCtx` / `BlockEnv` / balance seeds from a `ctx { … }`
/// block. `msg::` fields (and a clock mirror of `sys::now`/`timestamp`) seed
/// `let ctx`; `sys::{now,timestamp,chainid,block_number}` overlay `w.block`;
/// `sys::balance` overlays `w.balances` when `self_balance` is `Some`.
///
/// `name_var` is [`alloc_unique`] for properties (bare `sender`) and
/// [`alloc_ctx_var`] for invariants (`ctx_sender`).
pub(crate) fn ctx_setup(
    ctx_spec: &ContextSpec,
    pin_ctx: &LeanExprCtx<'_>,
    used: &mut HashSet<String>,
    self_balance: Option<(&str, &str)>,
    mut name_var: impl FnMut(&str, &mut HashSet<String>) -> String,
) -> CtxSetup {
    let mut quant: Vec<(String, String)> = Vec::new();
    let mut ctx_seeds: Vec<String> = Vec::new();
    let mut origin_seed: Option<String> = None;
    let mut block_seeds: Vec<String> = Vec::new();
    let mut balance_line: Option<String> = None;

    for e in &ctx_spec.entries {
        match e.namespace.as_str() {
            "msg" => {
                let lean_field = e.field.as_str();
                let val = match &e.value {
                    None => {
                        let var = name_var(&e.field, used);
                        quant.push((var.clone(), ctx_lean_type("msg", &e.field)));
                        var
                    }
                    Some(v) => super::spec_frame::print_context_field(v, pin_ctx, super::spec_frame::msg_field_lean_type(lean_field)),
                };
                // In the EVM domain the incoming message was created at the
                // block time (P9), so pinning one pins the other.
                if lean_field == "timestamp" {
                    block_seeds.push(format!("timestamp := {val}"));
                }
                // A top-level message comes from an externally owned
                // account: its sender is the transaction origin (P9, SL-22).
                ctx_seeds.push(format!("{} := {}", lean_field, val));
                if lean_field == "sender" {
                    ctx_seeds.push(format!("origin := {val}"));
                }
            }
            "sys" => {
                if let Some((block_field, ty)) = sys_block_field(&e.field) {
                    let val = match &e.value {
                        None => {
                            let var = name_var(&e.field, used);
                            quant.push((var.clone(), ty.to_string()));
                            var
                        }
                        Some(v) => super::spec_frame::print_context_field(v, pin_ctx, ty),
                    };
                    block_seeds.push(format!("{} := {}", block_field, val));
                    // Clock mirror: init seeds without `world_var` read
                    // `ctx.timestamp` (B-26), the message's creation time,
                    // which is the block time in the EVM domain (P9).
                    if block_field == "timestamp" {
                        ctx_seeds.push(format!("timestamp := {}", val));
                    }
                } else if e.field == "balance" {
                    let val = match &e.value {
                        None => {
                            let var = name_var(&e.field, used);
                            quant.push((var.clone(), "Cambrian.U256".to_string()));
                            var
                        }
                        Some(v) => gen_expr(v, pin_ctx),
                    };
                    if let Some((ename, inst)) = self_balance {
                        balance_line = Some(format!(
                            "let w := {}\n",
                            sys_balance_world_update("w", ename, inst, &val),
                        ));
                    }
                } else if e.field == "origin" {
                    let val = match &e.value {
                        None => {
                            let var = name_var(&e.field, used);
                            quant.push((var.clone(), "Cambrian.Address".to_string()));
                            var
                        }
                        Some(v) => super::spec_frame::print_context_field(v, pin_ctx, "Cambrian.Address"),
                    };
                    origin_seed = Some(val);
                } else if e.value.is_none() {
                    let var = name_var(&e.field, used);
                    quant.push((var, "Cambrian.U256".to_string()));
                }
            }
            _ => {}
        }
    }

    // A pinned or sampled `sys::origin` replaces the sender-derived one.
    if let Some(origin) = origin_seed {
        ctx_seeds.retain(|s| !s.starts_with("origin := "));
        ctx_seeds.push(format!("origin := {origin}"));
    }
    let ctx_line = if ctx_seeds.is_empty() {
        "let ctx : Cambrian.MsgCtx := Cambrian.MsgCtx.default\n".to_string()
    } else {
        format!(
            "let ctx : Cambrian.MsgCtx := {{ Cambrian.MsgCtx.default with {} }}\n",
            ctx_seeds.join(", "),
        )
    };
    let block_line = if block_seeds.is_empty() {
        None
    } else {
        Some(format!(
            "let w := {{ w with block := {{ w.block with {} }} }}\n",
            block_seeds.join(", "),
        ))
    };
    CtxSetup {
        quant,
        ctx_line,
        block_line,
        balance_line,
    }
}

fn ctx_lean_type(namespace: &str, field: &str) -> String {
    match (namespace, field) {
        ("msg", "sender") => "Cambrian.Address".to_string(),
        ("msg", "value") => "Cambrian.U256".to_string(),
        _ => "Cambrian.U256".to_string(),
    }
}

/// `let inst : <E>.Identity := …` — every identity member is filled
/// (init pin or `State.default` fallback). Test/property style.
pub(crate) fn format_init_instance(
    entity: &Entity,
    init: &[(String, Expr)],
    ctx: &LeanExprCtx<'_>,
) -> String {
    format_init_instance_named(entity, init, "inst", ctx)
}

pub(crate) fn format_init_instance_named(
    entity: &Entity,
    init: &[(String, Expr)],
    inst_var: &str,
    ctx: &LeanExprCtx<'_>,
) -> String {
    let id_members: Vec<&crate::ast::Member> =
        entity.members.iter().filter(|m| m.is_identity).collect();
    if id_members.is_empty() {
        return format!("let {} : {}.Identity := {{}}", inst_var, entity.name);
    }
    let pieces: Vec<String> = id_members
        .iter()
        .map(|m| {
            let init_expr = init.iter().find(|(n, _)| n == &m.name).map(|(_, e)| e);
            match init_expr {
                Some(e) => format!("{} := {}", m.name, pin_term(e, ctx)),
                None => format!("{} := ({}.State.default).{}", m.name, entity.name, m.name),
            }
        })
        .collect();
    format!(
        "let {} : {}.Identity := {{ {} }}",
        inst_var,
        entity.name,
        pieces.join(", "),
    )
}

fn is_identity_member(entity: &Entity, name: &str) -> bool {
    entity
        .members
        .iter()
        .any(|m| m.is_identity && m.name == name)
}

/// One or two `let w` lines. World-only init fields (`sys::balance` /
/// `chainid` / `blockNumber`) cannot sit on the introducing `let w` RHS;
/// they rebind after a default world exists.
/// C50: a default-profile spec whose body never calls the init route starts
/// where Foundry's `setUp` does — the init route run with default arguments —
/// and then applies its `with` pins over that state, as `vm.store` does.
/// `None` when the C50 start does not apply (no init route, the body calls
/// it, or the predictable profile, which is frozen).
///
/// An init route that can fail returns `RouteResult`; a reverting `setUp`
/// fails the whole Foundry suite, so the rest of the statement sits under
/// `RouteResult.okAnd (init …) (fun w => …)` — init success is part of the
/// claim, never a vacuous hypothesis. `C50Start::close` then tells the caller
/// to close that lambda after the body.
pub(crate) struct C50Start {
    pub lines: Vec<String>,
    pub close: bool,
}

impl C50Start {
    /// Close the `okAnd` lambda opened by a fallible init start.
    pub(crate) fn finish(&self, out: &mut String) {
        if self.close {
            if !out.ends_with('\n') {
                out.push('\n');
            }
            push_indent(out, 1);
            out.push_str(")\n");
        }
    }
}

pub(crate) fn c50_world_lets(
    program: &crate::ast::Program,
    entity: &Entity,
    init: &[(String, Expr)],
    steps: &[crate::ast::TestStep],
    predictable: bool,
    init_world_ctx: &LeanExprCtx<'_>,
    world_ctx: &LeanExprCtx<'_>,
    ctor_msg: &str,
) -> Option<C50Start> {
    if predictable {
        return None;
    }
    // Foundry's `setUp` deploys no default instance when the body deploys the
    // subject itself (as a peer): the world starts without one, so the
    // subject's identity is not occupied before the body's deploys run.
    if deploys_subject(entity, steps) {
        return Some(C50Start {
            lines: vec!["let w : Cambrian.Generated.World := Cambrian.Generated.World.default".to_string()],
            close: false,
        });
    }
    let route = crate::codegen::evm_test_codegen::find_init_route(entity)?;
    // The body's own init call is the start.
    let own_start = steps.iter().any(|s| match s {
        crate::ast::TestStep::Call { target: None, route: r, .. } => *r == route.name,
        crate::ast::TestStep::DeployPeer { entity: e, .. } => *e == entity.name,
        _ => false,
    });
    if own_start {
        return None;
    }
    let fallible = crate::codegen::lean::route::route_fail_mode(program, entity, route);
    let identity: Vec<(String, Expr)> =
        init.iter().filter(|(n, _)| is_identity_member(entity, n)).cloned().collect();
    let mut lines = format_world_lets(entity, &identity, init_world_ctx, world_ctx);
    let host = super::host::spec_host_arg(program, &entity.name, &route.name);
    let mut call = format!("{}.Routes.{} {host}w inst {ctor_msg}", entity.name, route.name);
    for _ in &route.params {
        call.push_str(" default");
    }
    lines.push(if fallible {
        format!("Cambrian.RouteResult.okAnd ({call}) (fun w =>")
    } else {
        format!("let w := {call}")
    });
    let pins: Vec<(String, Expr)> =
        init.iter().filter(|(n, _)| !is_identity_member(entity, n)).cloned().collect();
    if !pins.is_empty() {
        lines.push(pin_world_line(entity, &pins, world_ctx));
    }
    Some(C50Start { lines, close: fallible })
}

/// The map pins with a key that a body `let` binds, apart from the other pins.
/// They are written after those `let`s, as Foundry writes them before the
/// first call ([`pin_maps_after_lets`]); printed at the start, the key would be
/// a name Lean binds as an implicit parameter of the whole statement.
pub(crate) fn split_let_keyed(
    init: &[(String, Expr)],
    steps: &[crate::ast::TestStep],
    predictable: bool,
) -> (Vec<(String, Expr)>, Vec<(String, Expr)>) {
    let lets = lets_before_first_call(steps);
    init.iter().cloned().partition(|(_, e)| predictable || let_keys(e, &lets).is_empty())
}

fn deploys_subject(entity: &Entity, steps: &[crate::ast::TestStep]) -> bool {
    steps.iter().any(|s| matches!(s, crate::ast::TestStep::DeployPeer { entity: e, .. } if *e == entity.name))
}

fn lets_before_first_call(steps: &[crate::ast::TestStep]) -> Vec<&str> {
    use crate::ast::TestStep;
    steps
        .iter()
        .take_while(|s| !matches!(s, TestStep::Call { .. }))
        .filter_map(|s| match s {
            TestStep::Let { name, .. } => Some(name.as_str()),
            _ => None,
        })
        .collect()
}

/// The `lets` a map-literal pin names as keys.
pub(crate) fn let_keys(pin: &Expr, lets: &[&str]) -> Vec<String> {
    match &pin.kind {
        crate::ast::ExprKind::RecordConstruct(name, pairs) if name == "__HashMap" => {
            pairs.iter().map(|(k, _)| k).filter(|k| lets.contains(&k.as_str())).cloned().collect()
        }
        _ => Vec::new(),
    }
}

/// The `let`s whose values the `late` pins need as keys.
pub(crate) fn late_key_names(late: &[(String, Expr)], steps: &[crate::ast::TestStep]) -> Vec<String> {
    let lets = lets_before_first_call(steps);
    late.iter().flat_map(|(_, e)| let_keys(e, &lets)).collect()
}

/// The line that writes the `late` map pins. A subject the body deploys itself
/// takes no pins ([`c50_world_lets`]).
pub(crate) fn late_pin_line(
    entity: &Entity,
    late: &[(String, Expr)],
    steps: &[crate::ast::TestStep],
    world_ctx: &LeanExprCtx<'_>,
) -> Option<String> {
    (!late.is_empty() && !deploys_subject(entity, steps)).then(|| pin_world_line(entity, late, world_ctx))
}

/// Writes the `late` map pins right after the last `let` among `events` that
/// binds one of their keys.
pub(crate) fn pin_maps_after_lets(
    entity: &Entity,
    late: &[(String, Expr)],
    steps: &[crate::ast::TestStep],
    world_ctx: &LeanExprCtx<'_>,
    events: &mut Vec<super::spec_steps::SpecEvent>,
) {
    use super::spec_steps::SpecEvent;
    let Some(line) = late_pin_line(entity, late, steps, world_ctx) else { return };
    let keys = late_key_names(late, steps);
    let call = events
        .iter()
        .position(|e| matches!(e, SpecEvent::RawCall { .. } | SpecEvent::WrappedCall { .. }))
        .unwrap_or(events.len());
    let at = events[..call]
        .iter()
        .rposition(|e| matches!(e, SpecEvent::Let { name, .. } if keys.contains(name)))
        .map_or(0, |i| i + 1);
    events.insert(at, SpecEvent::PinMaps(line));
}

/// `let w := …` with the subject's members set to `pins`.
pub(crate) fn pin_world_line(entity: &Entity, pins: &[(String, Expr)], world_ctx: &LeanExprCtx<'_>) -> String {
    let pins: Vec<String> = pins.iter().map(|(n, e)| pin_fields(entity, n, e, world_ctx)).collect();
    format!(
        "let w := Cambrian.Generated.World.with{} w inst ({{ (Cambrian.Generated.World.{} w inst) with {} }})",
        entity.name,
        super::world::entity_field_name(&entity.name),
        pins.join(", "),
    )
}

pub(crate) fn format_world_lets(
    entity: &Entity,
    init: &[(String, Expr)],
    init_ctx: &LeanExprCtx<'_>,
    world_ctx: &LeanExprCtx<'_>,
) -> Vec<String> {
    let needs_world = init
        .iter()
        .any(|(n, e)| !is_identity_member(entity, n) && expr_needs_world(entity, e));
    if !needs_world {
        return vec![format_init_world(entity, init, init_ctx)];
    }
    vec![
        format!(
            "let w : Cambrian.Generated.World := Cambrian.Generated.World.with{} Cambrian.Generated.World.default inst ({}.State.default)",
            entity.name, entity.name
        ),
        format_init_world_rebind(entity, init, world_ctx),
    ]
}

fn format_init_world(entity: &Entity, init: &[(String, Expr)], ctx: &LeanExprCtx<'_>) -> String {
    let state_expr = state_expr(entity, init, ctx);
    format!(
        "let w : Cambrian.Generated.World := Cambrian.Generated.World.with{} Cambrian.Generated.World.default inst ({})",
        entity.name, state_expr,
    )
}

fn format_init_world_rebind(
    entity: &Entity,
    init: &[(String, Expr)],
    ctx: &LeanExprCtx<'_>,
) -> String {
    let state_expr = state_expr(entity, init, ctx);
    format!(
        "let w := Cambrian.Generated.World.with{} w inst ({})",
        entity.name, state_expr,
    )
}

pub(crate) fn state_expr(entity: &Entity, init: &[(String, Expr)], ctx: &LeanExprCtx<'_>) -> String {
    state_expr_named(entity, init, "inst", ctx)
}

/// Like [`state_expr`], but identity members project from `inst_var` (e.g.
/// `t0_inst`) instead of the harness-default `inst` binder.
pub(crate) fn state_expr_named(
    entity: &Entity,
    init: &[(String, Expr)],
    inst_var: &str,
    ctx: &LeanExprCtx<'_>,
) -> String {
    let mut state_updates: Vec<String> = Vec::new();
    for m in &entity.members {
        if m.is_identity {
            state_updates.push(format!("{} := {}.{}", m.name, inst_var, m.name));
            continue;
        }
        if let Some((_, e)) = init.iter().find(|(n, _)| n == &m.name) {
            state_updates.push(pin_fields(entity, &m.name, e, ctx));
        }
    }
    if state_updates.is_empty() {
        format!("{}.State.default", entity.name)
    } else {
        format!(
            "{{ {}.State.default with {} }}",
            entity.name,
            state_updates.join(", "),
        )
    }
}

/// Emit `let ctx` / `let inst` / `let w` / overlays at `indent`.
pub(crate) fn emit_prefix_lets(
    out: &mut String,
    indent: usize,
    setup: &CtxSetup,
    inst_line: &str,
    world_lets: &[String],
) {
    push_indent(out, indent);
    out.push_str(&setup.ctx_line);
    push_indent(out, indent);
    out.push_str(inst_line);
    out.push('\n');
    for line in world_lets {
        push_indent(out, indent);
        out.push_str(line);
        if !line.ends_with('\n') {
            out.push('\n');
        }
    }
    if let Some(bl) = &setup.block_line {
        push_indent(out, indent);
        out.push_str(bl);
    }
    if let Some(bl) = &setup.balance_line {
        push_indent(out, indent);
        out.push_str(bl);
    }
}

/// A `with` pin's or an `init` seed's value. On the default profile it prints
/// from the checked spec; the one value with no checked expression is a
/// `m: *` field, whose value is the quantified variable of the same name.
pub(crate) fn pin_term(e: &Expr, ctx: &LeanExprCtx<'_>) -> String {
    if !ctx.type_ctx.use_predictable_profile {
        if let Some(t) = super::spec_frame::print(e, ctx) {
            return t;
        }
        if let crate::ast::ExprKind::Ident(n) = &e.kind {
            return crate::codegen::lean::core::types::lean_safe_ident(n);
        }
    }
    gen_expr(e, ctx)
}

/// `m := value` for a pin or seed, plus `m_keys := …` when `m` keeps a key
/// list and the value is a map literal (its rows' keys, P11b-6f).
pub(crate) fn pin_fields(entity: &Entity, member: &str, e: &Expr, ctx: &LeanExprCtx<'_>) -> String {
    let mut out = format!("{member} := {}", pin_term(e, ctx));
    let keyed = entity.members.iter().any(|m| {
        m.name == member
            && crate::codegen::lean::core::map_analysis::member_is_hashmap(m)
            && crate::codegen::lean::core::map_analysis::member_needs_keys_list(entity, member)
    });
    if keyed {
        if let Some(keys) = super::spec_frame::print_map_pin_keys(e, ctx) {
            out.push_str(&format!(", {member}_keys := {keys}"));
        }
    }
    out
}
