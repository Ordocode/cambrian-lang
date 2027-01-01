// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! Solidity printer for checked pure functions (P2b).
//!
//! The input is a [`CheckedFn`]: every node carries its type and every integer
//! conversion is an explicit node, so each printed expression has the Solidity
//! type of its node and nothing is re-inferred here. Statements come out in
//! evaluation order. A tuple value is a list of component values, because
//! Solidity has no tuple-typed locals.

use std::cell::{Cell, RefCell};
use std::collections::{HashMap, HashSet};

use cambrian_core::U256;

use super::create2::gen_create2_address_expr;
use super::ctx::EvmCtx;
use super::equality::{gen_eq, is_structural};
use super::expr::{binop_str, sol_msg_field, sol_sys_field, solidity_string_literal};

use super::option::{option_tag_none_cond, option_tag_some_cond};
use super::scratch::EmitScratch;
use super::state::{is_payload_enum, payload_enum_construct, payload_enum_field_name};
use super::types::{is_own_sol_type, refill, Naming, FILE_ALIAS, sol_field_ident, store_in_pieces, sol_sanitize_ident, wrap_checked_narrow_cast, zero_value};
use super::wrapping::gen_wrapping_call;
use crate::analysis::builtin_registry::{BuiltinId, EvmFn, MathFn};
use crate::ast::{BinOp, Entity, ExprId, Program, Type, UnaryOp};
use crate::codegen::std_str::ParseStrMeta;
use crate::codegen::stdlib::{gen_std_call_evm, gen_std_try_parse_evm};
use crate::ir::cast::ExplicitCast;
use crate::ir::checked::{
    action_exprs, cannot_fail, Action, Arm, ArmPattern, Binder, Binding, BindingId, Callee, CheckedFn, CheckedPhase, CheckedRoute, CheckedTransform,
    Collect, Conversion, Fold, FormatPiece, Guard, Iter, PureFnRef, Stage,
    MessageTarget, Sender, StateVersion, TExpr, TExprKind, ThrowTarget, TraceRead, Update,
};
use crate::ir::checked::TypedProgram;
use crate::ir::place::StorageOp;
use crate::ir::scoped_types::ScopedTypes;
use crate::ir::ty::{NominalKind, Scalar, Ty};
use crate::target::Domain;

/// A clock read in test or handler code goes through the cheatcodes: after a
/// `vm.warp` / `vm.roll` in the same function, via-IR with the optimizer may
/// reuse an earlier `block.timestamp` / `block.number`.
fn harness_clock(read: Option<&'static str>) -> Option<&'static str> {
    match read {
        Some("block.timestamp") => Some("vm.getBlockTimestamp()"),
        Some("block.number") => Some("vm.getBlockNumber()"),
        other => other,
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Frame {
    /// A file-scope function.
    Free,
    /// An `internal` function inside `library { … }`.
    Library,
}

pub(crate) fn gen_checked_pure_fn(
    f: &CheckedFn,
    frame: Frame,
    total_fns: &HashSet<PureFnRef>,
    ctx: &EvmCtx,
    scratch: &RefCell<EmitScratch>,
) -> String {
    let row_to_keys = f.body.any(&mut |n| match &n.kind {
        TExprKind::Call(Callee::Pure(r), args) => ctx
            .lookup_pure_fn_keys_params(&r.name, r.library.as_deref())
            .unwrap_or_default()
            .iter()
            .any(|(i, _)| matches!(args[*i].kind, TExprKind::MapRead(..))),
        _ => false,
    });
    if row_to_keys {
        let indent = if frame == Frame::Library { "    " } else { "" };
        return format!(
            "{indent}// X01: `{}`: a row of a map has no key array to iterate {}\n",
            f.name,
            crate::codegen::solidity::unlowered::UNLOWERED_VALUE_MARKER
        );
    }
    let mut p = Printer {
        bindings: &f.bindings,
        total_fns,
        route: None,
        hoist: None,
        outer: HashSet::new(),
        sidecars: HashMap::new(),
        inner_sidecars: HashMap::new(),
        key_arrays: HashMap::new(),
        ctx,
        scratch,
        values: vec![None; f.bindings.len()],
        predeclared: HashSet::new(),
        subst: HashMap::new(),
        scopes: vec![Vec::new()],
        tmp: 0,
        lines: Vec::new(),
        depth: 0,
        harness: None,
        macros: None,
        skip_root: None,
        contract: None,
    };
    let exists = ctx
        .lookup_pure_fn_exists_params(&f.name, f.library.as_deref())
        .unwrap_or_default();
    let inner = ctx
        .lookup_pure_fn_inner_exists_params(&f.name, f.library.as_deref())
        .unwrap_or_default();
    let keys = ctx
        .lookup_pure_fn_keys_params(&f.name, f.library.as_deref())
        .unwrap_or_default();
    let params: Vec<String> = f
        .params
        .iter()
        .enumerate()
        .map(|(i, id)| {
            let b = &f.bindings[id.0 as usize];
            if matches!(b.ty, Ty::Tuple(_)) {
                panic!(
                    "checked printer: tuple parameter `{}` of `{}`",
                    b.name, f.name
                );
            }
            let name = p.fresh(&b.name);
            p.values[id.0 as usize] = Some(V::One(name.clone()));
            // A map read only through its key array stays unnamed (solc 5667).
            let param = if matches!(b.ty, Ty::Map(..)) && !reads_besides_keys(&f.body, *id) {
                p.decl(&b.ty)
            } else {
                format!("{} {}", p.decl(&b.ty), name)
            };
            let param = match &b.ty {
                // `.exists(k)` reads the caller's `<map>_exists` companion.
                Ty::Map(k, _) if exists.iter().any(|(j, _)| *j == i) => {
                    let sidecar = p.fresh(&format!("{name}_exists"));
                    p.sidecars.insert(*id, sidecar.clone());
                    format!("{param}, mapping({} => bool) storage {sidecar}", p.base(k))
                }
                _ => param,
            };
            let param = match &b.ty {
                Ty::Map(k, v) if inner.iter().any(|(j, _)| *j == i) => {
                    let Ty::Map(j, _) = &**v else { unreachable!("inner companion of a flat map") };
                    let sidecar = p.fresh(&format!("{name}_inner_exists"));
                    p.inner_sidecars.insert(*id, sidecar.clone());
                    format!(
                        "{param}, mapping({} => mapping({} => bool)) storage {sidecar}",
                        p.base(k),
                        p.base(j)
                    )
                }
                _ => param,
            };
            match &b.ty {
                Ty::Map(k, _) if keys.iter().any(|(j, _)| *j == i) => {
                    let arr = p.fresh(&format!("{name}_keys"));
                    p.key_arrays.insert(*id, arr.clone());
                    format!("{param}, {}[] storage {arr}", p.base(k))
                }
                _ => param,
            }
        })
        .collect();
    let ret = match &f.result {
        Ty::Tuple(ts) => ts.iter().map(|t| p.decl(t)).collect::<Vec<_>>().join(", "),
        t => p.decl(t),
    };
    let value = p.expr(&f.body);
    let value = match value {
        V::One(v) => v,
        V::Many(vs) => format!(
            "({})",
            vs.into_iter().map(V::one).collect::<Vec<_>>().join(", ")
        ),
    };
    p.emit(format!("return {value};"));
    let reads_storage = f
        .params
        .iter()
        .any(|id| matches!(f.bindings[id.0 as usize].ty, Ty::Map(..)));
    let mutability = if reads_storage { "view" } else { "pure" };
    let (head, base) = match frame {
        Frame::Free => (
            format!(
                "function {}({}) {mutability} returns ({ret}) {{\n",
                f.name,
                params.join(", ")
            ),
            0,
        ),
        Frame::Library => (
            format!(
                "    function {}({}) internal {mutability} returns ({ret}) {{\n",
                f.name,
                params.join(", ")
            ),
            1,
        ),
    };
    let mut out = head;
    for (depth, line) in &p.lines {
        out.push_str(&"    ".repeat(base + depth + 1));
        out.push_str(line);
        out.push('\n');
    }
    out.push_str(&"    ".repeat(base));
    out.push_str("}\n");
    out
}

/// A closed expression from the checked IR (P11b-6f): an entity constant's
/// value or a member's default. Returns the statements it needs first (a
/// constant needs none) and the value.
pub(crate) fn print_closed_expr(
    value: &TExpr,
    bindings: &[crate::ir::checked::Binding],
    total_fns: &HashSet<PureFnRef>,
    contract: Option<&Entity>,
    ctx: &EvmCtx,
    scratch: &RefCell<EmitScratch>,
) -> (Vec<String>, String) {
    let mut p = Printer {
        bindings,
        total_fns,
        route: None,
        hoist: None,
        outer: HashSet::new(),
        sidecars: HashMap::new(),
        inner_sidecars: HashMap::new(),
        key_arrays: HashMap::new(),
        ctx,
        scratch,
        values: vec![None; bindings.len()],
        predeclared: HashSet::new(),
        subst: HashMap::new(),
        scopes: vec![Vec::new()],
        tmp: 0,
        lines: Vec::new(),
        depth: 0,
        harness: None,
        macros: None,
        skip_root: None,
        contract,
    };
    let v = p.expr(value).one();
    let lines = p
        .lines
        .into_iter()
        .map(|(depth, line)| format!("{}{line}", "    ".repeat(depth)))
        .collect();
    (lines, v)
}

/// The Solidity declaration type of a local of checked type `ty`
/// (`T memory` for reference types).
pub(crate) fn sol_decl_type(ty: &Ty, ctx: &EvmCtx, scratch: &RefCell<EmitScratch>) -> String {
    let total_fns = HashSet::new();
    let p = Printer {
        bindings: &[],
        total_fns: &total_fns,
        route: None,
        hoist: None,
        outer: HashSet::new(),
        sidecars: HashMap::new(),
        inner_sidecars: HashMap::new(),
        key_arrays: HashMap::new(),
        ctx,
        scratch,
        values: Vec::new(),
        predeclared: HashSet::new(),
        subst: HashMap::new(),
        scopes: vec![Vec::new()],
        tmp: 0,
        lines: Vec::new(),
        depth: 0,
        harness: None,
        macros: None,
        skip_root: None,
        contract: None,
    };
    p.decl(ty)
}

/// Whether the checked route printer owns `r`, or why not. The remaining
/// routes stay on the legacy printer until P11b-6 refuses them.
pub(crate) fn checked_route_printable(
    r: &CheckedRoute,
    layout: &RouteLayout<'_>,
    typed: &TypedProgram,
    ctx: &EvmCtx,
) -> Result<(), &'static str> {
    if r.params
        .iter()
        .any(|id| !printable_slot(&r.bindings[id.0 as usize].ty))
    {
        return Err("map or tuple parameter");
    }
    let mut exprs = Vec::new();
    for phase in &r.phases {
        crate::ir::checked::action_exprs(&phase.actions, &mut exprs);
    }
    let defaultless_none = |e: &TExpr| {
        e.any(&mut |n| matches!(n.kind, TExprKind::None) && !matches!(&n.ty, Ty::Option(t) if has_default_payload(t)))
    };
    if exprs.into_iter().any(defaultless_none) {
        return Err("`none` of an `Option` whose payload is a record, enum or tuple");
    }
    let plain = |e: &TExpr| printable_expr(e, &r.entity, false, ctx);
    let guard = |g: &Guard| match g {
        Guard::Where { cond, throw } => plain(cond) && printable_throw(throw, &plain),
        Guard::From { sender, throw } => {
            let args = match sender {
                Sender::Member(_) => &[][..],
                Sender::Entity { args, .. } => args,
            };
            args.iter().all(plain) && throw.as_ref().is_none_or(|t| printable_throw(t, &plain))
        }
    };
    if !r.guards.iter().all(guard) {
        return Err("guard expression");
    }
    cross_phase_bindings(r)?;
    let mutable = mutable_members(layout.entity);
    let action_expr = |e: &TExpr| printable_expr(e, &r.entity, true, ctx);
    let unit = ActionUnit {
        ok: &action_expr,
        entity: &r.entity,
        identity: &layout.identity,
        bindings: &r.bindings,
    };
    for (i, phase) in r.phases.iter().enumerate() {
        if !phase.guards.iter().all(guard) {
            return Err("guard expression");
        }
        printable_phase(r, phase, layout.program, ctx, &plain)?;
        phase_snapshots(r, i, &mutable, &typed.total_fns)?;
        unit.actions(&phase.actions)?;
    }
    Ok(())
}

fn printable_phase(
    r: &CheckedRoute,
    phase: &CheckedPhase,
    program: &Program,
    ctx: &EvmCtx,
    plain: &impl Fn(&TExpr) -> bool,
) -> Result<(), &'static str> {
    let mut seen = HashSet::new();
    if !phase.transforms.iter().all(|t| seen.insert(t.member.as_str())) {
        return Err("two transforms of one member");
    }
    let pushed: HashSet<&str> = phase
        .transforms
        .iter()
        .filter(|t| matches!(t.update, Update::Push(_)))
        .map(|t| t.member.as_str())
        .collect();
    let reads_pushed = |e: &TExpr| {
        e.any(&mut |n| {
            matches!(&n.kind, TExprKind::State { member, version: StateVersion::Committed }
                if pushed.contains(member.as_str()))
        })
    };
    for (i, t) in phase.transforms.iter().enumerate() {
        // A map transform reading `^m` of a map, a pushed or a cleared Vec the
        // phase writes runs after the commit, where `^m` is storage itself.
        // Deferred maps commit one after another, so it must not read the
        // entry value of a member committed before it, in any operand (key,
        // value, condition or `let`), nor `^` of its own or a later deferred
        // map.
        let written: HashSet<&str> = phase.transforms.iter().map(|t| t.member.as_str()).collect();
        let later: HashSet<&str> = phase.transforms[i..]
            .iter()
            .filter(|o| deferred_map(o, phase))
            .map(|o| o.member.as_str())
            .collect();
        let deferred = deferred_map(t, phase);
        let committed = |member: &str| written.contains(member) && !later.contains(member);
        let stale = Cell::new(false);
        let map_value = |e: &TExpr| {
            if !deferred {
                return plain(e);
            }
            if e.any(&mut |n| {
                matches!(&n.kind, TExprKind::State { member, version: StateVersion::Entry } if committed(member))
            }) {
                stale.set(true);
                return false;
            }
            printable_expr(e, &r.entity, true, ctx)
                && !e.any(&mut |n| {
                    matches!(&n.kind, TExprKind::State { member, version: StateVersion::Committed }
                        if matches!(n.ty, Ty::Map(..)) && later.contains(member.as_str()))
                })
        };
        if matches!(&t.update, Update::Value(e) | Update::Push(e) if reads_pushed(e)) {
            return Err("`^` read of a pushed Vec");
        }
        if let Some(e) = deferred_transform(t) {
            deferred_printable(t, phase)?;
            let storable = match &t.update {
                Update::Push(_) => printable_member(&e.ty, program),
                _ => printable_value(&e.ty, program),
            };
            if !(storable && printable_expr(e, &r.entity, true, ctx)) {
                return Err("transform");
            }
            continue;
        }
        if let Some(member) = cleared_vec(t) {
            let reads_cleared = |e: &TExpr| {
                e.any(&mut |n| {
                    matches!(&n.kind, TExprKind::State { member: m, version: StateVersion::Committed }
                        if m == member)
                })
            };
            if phase.transforms.iter().any(|o| match &o.update {
                Update::Value(e) | Update::Push(e) => reads_cleared(e),
                Update::Map(_) => false,
            }) {
                return Err("`^` read of a cleared Vec");
            }
            continue;
        }
        let ok = match &t.update {
            Update::Value(e) => printable_value(&e.ty, program) && plain(e),
            Update::Push(e) => printable_member(&e.ty, program) && plain(e),
            Update::Map(ops) => {
                let mut ok = true;
                for op in ops {
                    op.walk(&mut |op| {
                        ok &= match op {
                            StorageOp::MapInsert(_, k, v) | StorageOp::MapUpdate(_, k, v) => {
                                !matches!(v.ty, Ty::Map(..)) && map_value(k) && map_value(v)
                            }
                            StorageOp::MapRemove(_, k) | StorageOp::Entry(_, k, _) => map_value(k),
                            StorageOp::MapClear(_) => true,
                            StorageOp::Let(b, v, _) => !matches!(b, Binder::Tuple(_)) && map_value(v),
                            StorageOp::If(c, ..) => map_value(c),
                            StorageOp::Alias(..) => unreachable!("the checker splices aliases"),
                        };
                    });
                }
                ok
            }
        };
        if stale.get() {
            return Err(STALE_ENTRY_READ);
        }
        if !ok {
            return Err("transform");
        }
    }
    Ok(())
}

const STALE_ENTRY_READ: &str = "a map transform that reads `^` of a map or `Vec` the phase writes also reads the entry value of a member the phase writes: compute the new value from entry values instead of `^`, or split the transform over two phases";

/// Members a route other than the init route writes: a reentrant call can
/// change them while a phase runs.
fn mutable_members(entity: &Entity) -> HashSet<&str> {
    let init: HashSet<&str> = entity
        .routes
        .iter()
        .filter(|r| crate::ast::is_init_route(r))
        .map(|r| r.name.as_str())
        .collect();
    entity
        .members
        .iter()
        .filter(|m| m.transforms.iter().any(|t| !init.contains(t.route_name.as_str())))
        .map(|m| m.name.as_str())
        .collect()
}

/// The bindings a phase's top-level actions bind and a later phase reads.
/// They are declared before the first phase, whose blocks assign them.
fn cross_phase_bindings(r: &CheckedRoute) -> Result<HashSet<BindingId>, &'static str> {
    let mut out = HashSet::new();
    for (i, phase) in r.phases.iter().enumerate() {
        let mut bound = Vec::new();
        for a in &phase.actions {
            match a {
                Action::Let(b, _) | Action::LetSome(b, _) => binder_ids(b, &mut bound),
                Action::Capture { binding, .. } => bound.push(*binding),
                _ => {}
            }
        }
        let mut later = Vec::new();
        for p in &r.phases[i + 1..] {
            phase_exprs(p, &mut later);
        }
        for id in bound {
            let read = later
                .iter()
                .any(|e| e.any(&mut |n| matches!(n.kind, TExprKind::Local(x) if x == id)));
            if read {
                if !printable_binding(&r.bindings[id.0 as usize].ty) {
                    return Err("cross-phase tuple binding");
                }
                out.insert(id);
            }
        }
    }
    Ok(out)
}

/// `var`s captured inside an action `if`: they stay visible after it, zero
/// when their branch did not run, so they are declared before the first phase.
fn branch_captures(actions: &[Action], nested: bool, out: &mut Vec<BindingId>) {
    for a in actions {
        match a {
            Action::Capture { binding, .. } if nested => out.push(*binding),
            Action::If(_, t, f) => {
                branch_captures(t, true, out);
                branch_captures(f, true, out);
            }
            _ => {}
        }
    }
}

fn binder_ids(b: &Binder, out: &mut Vec<BindingId>) {
    match b {
        Binder::Bind(id) => out.push(*id),
        Binder::Tuple(bs) => bs.iter().for_each(|b| binder_ids(b, out)),
        Binder::Wildcard => {}
    }
}

pub(super) fn phase_exprs<'r>(p: &'r CheckedPhase, out: &mut Vec<&'r TExpr>) {
    for g in &p.guards {
        guard_exprs(g, out);
    }
    for t in &p.transforms {
        match &t.update {
            Update::Value(e) | Update::Push(e) => out.push(e),
            Update::Map(ops) => {
                for op in ops {
                    op.walk(&mut |op| match op {
                        StorageOp::MapInsert(_, k, v) | StorageOp::MapUpdate(_, k, v) => out.extend([k, v]),
                        StorageOp::MapRemove(_, k) | StorageOp::Entry(_, k, _) => out.push(k),
                        StorageOp::Let(_, v, _) | StorageOp::If(v, ..) => out.push(v),
                        StorageOp::MapClear(_) | StorageOp::Alias(..) => {}
                    });
                }
            }
        }
    }
    action_exprs(&p.actions, out);
}

pub(super) fn guard_exprs<'r>(g: &'r Guard, out: &mut Vec<&'r TExpr>) {
    let throw = match g {
        Guard::Where { cond, throw } => {
            out.push(cond);
            Some(throw)
        }
        Guard::From { sender, throw } => {
            if let Sender::Entity { args, .. } = sender {
                out.extend(args);
            }
            throw.as_ref()
        }
    };
    if let Some(ThrowTarget::Custom { args, .. }) = throw {
        out.extend(args);
    }
}

/// What a phase's actions read from snapshots rather than storage (C28, C29):
/// the entry value of a member the phase writes, or of one a reentrant call
/// can change once an outbound action has run. Both are taken before the
/// commit. A storage map cannot be copied, so a map read that needs its entry
/// value is evaluated there instead; it must not fail and must read only
/// values known before the commit.
struct Snapshots<'r> {
    entry: Vec<(String, Ty, Vec<ExprId>)>,
    hoisted: Vec<&'r TExpr>,
    loops: Vec<LoopSnap<'r>>,
}

/// An action loop that reads entry state through its own binders (or
/// iterates a map the phase writes): a pass before the commit evaluates the
/// reads once per iteration, and the loop reads them back by position.
struct LoopSnap<'r> {
    /// The `Action::For`, by address.
    at: usize,
    binder: &'r Binder,
    it: &'r Iter,
    /// The loop iterates the snapshot of its map's keys and values.
    iter: bool,
    reads: Vec<&'r TExpr>,
}

/// What a printed [`LoopSnap`] left for its loop.
#[derive(Default)]
struct LoopPrinted {
    keys: Option<String>,
    values: Option<String>,
    reads: Vec<(ExprId, String)>,
}

fn phase_snapshots<'r>(
    r: &'r CheckedRoute,
    index: usize,
    mutable: &HashSet<&str>,
    total: &HashSet<PureFnRef>,
) -> Result<Snapshots<'r>, &'static str> {
    let phase = &r.phases[index];
    let mut available: HashSet<BindingId> = r.params.iter().copied().collect();
    for p in &r.phases[..index] {
        for a in &p.actions {
            match a {
                Action::Let(b, _) | Action::LetSome(b, _) => {
                    let mut ids = Vec::new();
                    binder_ids(b, &mut ids);
                    available.extend(ids);
                }
                Action::Capture { binding, .. } => {
                    available.insert(*binding);
                }
                _ => {}
            }
        }
    }
    let mut s = Snap {
        value: phase
            .transforms
            .iter()
            .filter(|t| matches!(t.update, Update::Value(_)))
            .map(|t| t.member.as_str())
            .collect(),
        written: phase.transforms.iter().map(|t| t.member.as_str()).collect(),
        pushed: phase
            .transforms
            .iter()
            .filter(|t| matches!(t.update, Update::Push(_)))
            .map(|t| t.member.as_str())
            .collect(),
        mutable,
        available,
        total,
        called: false,
        looping: None,
        loop_binders: Vec::new(),
        safe_index: None,
        out: Snapshots { entry: Vec::new(), hoisted: Vec::new(), loops: Vec::new() },
    };
    s.actions(&phase.actions)?;
    Ok(s.out)
}

struct Snap<'r, 'm> {
    value: HashSet<&'r str>,
    written: HashSet<&'r str>,
    pushed: HashSet<&'r str>,
    mutable: &'m HashSet<&'m str>,
    available: HashSet<BindingId>,
    total: &'m HashSet<PureFnRef>,
    /// Whether an outbound action may have run before the current one.
    called: bool,
    /// The outermost action loop that can take a [`LoopSnap`], by index.
    looping: Option<usize>,
    loop_binders: Vec<BindingId>,
    /// `(xs, i)` for a loop `for i in 0..xs.len()`: `xs[i]` cannot fail.
    safe_index: Option<(BindingId, BindingId)>,
    out: Snapshots<'r>,
}

impl<'r> Snap<'r, '_> {
    fn actions(&mut self, actions: &'r [Action]) -> Result<(), &'static str> {
        for a in actions {
            let outbound = matches!(
                a,
                Action::Send { .. } | Action::Capture { .. } | Action::Deploy { .. } | Action::CallRoute { .. }
            );
            match a {
                Action::If(c, t, f) => {
                    self.expr(c)?;
                    let before = self.called;
                    self.actions(t)?;
                    let after_then = std::mem::replace(&mut self.called, before);
                    self.actions(f)?;
                    self.called |= after_then;
                }
                Action::For(b, it, body) => {
                    for e in it.operands() {
                        self.expr(e)?;
                    }
                    let stale = match it {
                        Iter::Keys(m) | Iter::Values(m) | Iter::Entries(m) => self.stale_map(m),
                        _ => false,
                    };
                    let snap = self.looping.is_none() && it.operands().into_iter().all(|e| self.hoistable(e));
                    if stale && !snap {
                        return Err("iteration of a map the phase writes");
                    }
                    if snap {
                        let mut ids = Vec::new();
                        binder_ids(b, &mut ids);
                        self.safe_index = match (it, ids.as_slice()) {
                            (Iter::Range(lo, hi), [i]) => match (&lo.kind, &hi.kind) {
                                (TExprKind::Int { value, .. }, TExprKind::Call(Callee::Builtin(BuiltinId::Len), xs))
                                    if value.is_zero() =>
                                {
                                    match xs.as_slice() {
                                        [TExpr { kind: TExprKind::Local(xs), .. }] => Some((*xs, *i)),
                                        _ => None,
                                    }
                                }
                                _ => None,
                            },
                            _ => None,
                        };
                        self.loop_binders = ids;
                        self.out.loops.push(LoopSnap {
                            at: a as *const Action as usize,
                            binder: b,
                            it,
                            iter: stale,
                            reads: Vec::new(),
                        });
                        self.looping = Some(self.out.loops.len() - 1);
                    }
                    // A later iteration runs after the body's outbound actions.
                    self.actions(body)?;
                    self.actions(body)?;
                    if snap {
                        self.looping = None;
                        self.loop_binders.clear();
                        self.safe_index = None;
                        if self.out.loops.last().is_some_and(|l| l.reads.is_empty() && !l.iter) {
                            self.out.loops.pop();
                        }
                    }
                }
                a => {
                    let mut es = Vec::new();
                    action_exprs(std::slice::from_ref(a), &mut es);
                    for e in es {
                        self.expr(e)?;
                    }
                }
            }
            self.called |= outbound;
        }
        Ok(())
    }

    fn expr(&mut self, e: &'r TExpr) -> Result<(), &'static str> {
        if let TExprKind::State { member, version } = &e.kind {
            let m = member.as_str();
            if matches!(e.ty, Ty::Map(..)) {
                return Ok(());
            }
            if *version == StateVersion::Committed {
                if self.pushed.contains(m) {
                    return Err("`^` read of a pushed Vec");
                }
                if self.value.contains(m) {
                    return Ok(());
                }
            }
            if self.written.contains(m) || self.called && self.mutable.contains(m) {
                match self.out.entry.iter_mut().find(|(n, ..)| n == m) {
                    Some((.., ids)) => {
                        if !ids.contains(&e.id) {
                            ids.push(e.id);
                        }
                    }
                    None => self.out.entry.push((member.clone(), e.ty.clone(), vec![e.id])),
                }
            }
            return Ok(());
        }
        if !matches!(e.ty, Ty::Map(..)) {
            // Every map operand counts: a pure function can take several.
            let mut needed = false;
            for (m, version) in e.children().into_iter().filter_map(map_state) {
                let written = self.written.contains(m);
                let reentrant = self.called && self.mutable.contains(m);
                needed |= match version {
                    StateVersion::Entry => written || reentrant,
                    StateVersion::Committed if written && self.called => {
                        return Err("committed read of a storage map after an outbound action");
                    }
                    StateVersion::Committed => !written && reentrant,
                };
            }
            if needed {
                if !self.hoistable(e) {
                    match self.looping {
                        Some(l) if self.loop_hoistable(e) => {
                            let reads = &mut self.out.loops[l].reads;
                            if !reads.iter().any(|h| h.id == e.id) {
                                reads.push(e);
                            }
                            return Ok(());
                        }
                        _ => return Err("entry read of a storage map the phase writes or an outbound call may change, with a key that can fail or a whole map: read `^m` for the committed value, or read it in a later phase"),
                    }
                }
                if !self.out.hoisted.iter().any(|h| h.id == e.id) {
                    self.out.hoisted.push(e);
                }
                return Ok(());
            }
        }
        for c in e.children() {
            self.expr(c)?;
        }
        Ok(())
    }

    /// `m` read at its entry value after the commit: written by the phase,
    /// or changeable by a reentrant call.
    fn stale_map(&self, m: &TExpr) -> bool {
        matches!(&m.kind, TExprKind::State { member, version: StateVersion::Entry }
            if self.written.contains(member.as_str()) || self.called && self.mutable.contains(member.as_str()))
    }

    /// [`Self::hoistable`] in a pass over the loop's iterations: its binders
    /// are bound, and `xs[i]` under `for i in 0..xs.len()` is in bounds.
    fn loop_hoistable(&self, e: &TExpr) -> bool {
        let safe = |n: &TExpr| match (&n.kind, self.safe_index) {
            (TExprKind::VecIndex(xs, i), Some((x, j))) => {
                matches!(xs.kind, TExprKind::Local(id) if id == x) && matches!(i.kind, TExprKind::Local(id) if id == j)
            }
            _ => false,
        };
        crate::ir::checked::cannot_fail_with(e, self.total, &safe)
            && !e.any(&mut |n| match &n.kind {
                TExprKind::Local(id) => !self.available.contains(id) && !self.loop_binders.contains(id),
                TExprKind::State { version, .. } => *version == StateVersion::Committed,
                TExprKind::Let { .. } | TExprKind::Fold(_) | TExprKind::Collect(_) | TExprKind::Match(..) => true,
                _ => false,
            })
    }

    fn hoistable(&self, e: &TExpr) -> bool {
        cannot_fail(e, self.total)
            && !e.any(&mut |n| match &n.kind {
                TExprKind::Local(id) => !self.available.contains(id),
                TExprKind::State { version, .. } => *version == StateVersion::Committed,
                TExprKind::Let { .. } | TExprKind::Fold(_) | TExprKind::Collect(_) | TExprKind::Match(..) => true,
                _ => false,
            })
    }
}

/// The storage map `e` reads, through `m[k]…` rows.
fn map_state(e: &TExpr) -> Option<(&str, StateVersion)> {
    if !matches!(e.ty, Ty::Map(..)) {
        return None;
    }
    match &e.kind {
        TExprKind::State { member, version } => Some((member, *version)),
        TExprKind::MapRead(base, _) => map_state(base),
        _ => None,
    }
}

fn printable_slot(ty: &Ty) -> bool {
    !matches!(ty, Ty::Map(..) | Ty::Tuple(_))
}

/// A binding the printer holds in one local per element: a word slot, or a
/// tuple of word slots (a captured multi-value result).
fn printable_binding(ty: &Ty) -> bool {
    match ty {
        Ty::Tuple(ts) => ts.iter().all(printable_slot),
        _ => printable_slot(ty),
    }
}

/// A member value the printer computes in memory and assigns to storage: a
/// word, an `Option` / `Vec` of words, or a record of such fields. A struct
/// holding an array of structs does not copy from memory to storage without
/// via-IR.
/// A transform writing an empty `Vec` to a `Vec<record>` member: Solidity
/// cannot copy an array of structs into storage, so the commit is `delete m`.
fn cleared_vec(t: &CheckedTransform) -> Option<&str> {
    match &t.update {
        Update::Value(TExpr { kind: TExprKind::Array(items), ty: Ty::Vec(elem), .. })
            if items.is_empty()
                && matches!(&**elem, Ty::Nominal(id) if id.kind == NominalKind::Record) =>
        {
            Some(&t.member)
        }
        _ => None,
    }
}

/// A value or push transform that reads `^m` of a storage map. `^m` is the
/// map after this phase's commit, so the transform is computed after the
/// commit, from storage.
fn deferred_transform(t: &CheckedTransform) -> Option<&TExpr> {
    let (Update::Value(e) | Update::Push(e)) = &t.update else {
        return None;
    };
    let reads_map = e.any(&mut |n| {
        matches!(n.kind, TExprKind::State { version: StateVersion::Committed, .. })
            && matches!(n.ty, Ty::Map(..))
    });
    if reads_map {
        Some(e)
    } else {
        None
    }
}

/// A map transform reading `^m` of a map, a pushed or a cleared Vec the phase
/// writes: none of these has a `next_<m>` local, so it runs after the commit.
fn deferred_map(t: &CheckedTransform, phase: &CheckedPhase) -> bool {
    let Update::Map(ops) = &t.update else { return false };
    let written: HashSet<&str> = phase.transforms.iter().map(|t| t.member.as_str()).collect();
    let in_place: HashSet<&str> = phase
        .transforms
        .iter()
        .filter(|t| matches!(t.update, Update::Push(_)) || cleared_vec(t).is_some())
        .map(|t| t.member.as_str())
        .collect();
    let reads = |e: &TExpr| {
        e.any(&mut |n| {
            matches!(&n.kind, TExprKind::State { member, version: StateVersion::Committed }
                if matches!(n.ty, Ty::Map(..)) && written.contains(member.as_str())
                    || in_place.contains(member.as_str()))
        })
    };
    let mut hit = false;
    for op in ops {
        op.walk(&mut |op| {
            hit |= match op {
                StorageOp::MapInsert(_, k, v) | StorageOp::MapUpdate(_, k, v) => reads(k) || reads(v),
                StorageOp::MapRemove(_, e)
                | StorageOp::Entry(_, e, _)
                | StorageOp::Alias(_, e, _)
                | StorageOp::Let(_, e, _)
                | StorageOp::If(e, ..) => reads(e),
                StorageOp::MapClear(_) => false,
            };
        });
    }
    hit
}

/// A deferred transform runs after the commit, so it must not read the entry
/// value of a member the phase writes, and no transform may read its own
/// `^` value before it exists.
fn deferred_printable(t: &CheckedTransform, phase: &CheckedPhase) -> Result<(), &'static str> {
    let written: HashSet<&str> = phase.transforms.iter().map(|t| t.member.as_str()).collect();
    let e = deferred_transform(t).expect("deferred transform");
    if e.any(&mut |n| {
        matches!(&n.kind, TExprKind::State { member, version: StateVersion::Entry }
            if written.contains(member.as_str()))
    }) {
        return Err("`^` map read beside an entry read of a written member");
    }
    let reads_own = |e: &TExpr| {
        e.any(&mut |n| {
            matches!(&n.kind, TExprKind::State { member, version: StateVersion::Committed }
                if *member == t.member)
        })
    };
    let read_elsewhere = phase.transforms.iter().any(|o| match &o.update {
        Update::Value(e) | Update::Push(e) => reads_own(e),
        Update::Map(ops) => {
            let mut hit = false;
            for op in ops {
                op.walk(&mut |op| {
                    hit |= match op {
                        StorageOp::MapInsert(_, k, v) | StorageOp::MapUpdate(_, k, v) => {
                            reads_own(k) || reads_own(v)
                        }
                        StorageOp::MapRemove(_, e)
                        | StorageOp::Entry(_, e, _)
                        | StorageOp::Alias(_, e, _)
                        | StorageOp::Let(_, e, _)
                        | StorageOp::If(e, ..) => reads_own(e),
                        StorageOp::MapClear(_) => false,
                    }
                });
            }
            hit
        }
    });
    if read_elsewhere {
        return Err("`^` read of a transform that reads `^` of a map");
    }
    Ok(())
}

/// A member value a transform writes whole: [`printable_member`], or a record
/// with `Vec`s of such records, which is stored field by field.
fn printable_value(ty: &Ty, program: &Program) -> bool {
    printable_member(ty, program)
        || matches!(ty, Ty::Nominal(id) if id.kind == NominalKind::Record
            && ScopedTypes::new(program, id.scope.clone()).record_fields(id).is_some_and(|fs| {
                fs.iter().all(|(_, t)| match t {
                    Ty::Vec(inner) if matches!(&**inner, Ty::Nominal(n) if n.kind == NominalKind::Record) => {
                        printable_member(inner, program)
                    }
                    Ty::Vec(inner) | Ty::Option(inner) => is_word(inner),
                    Ty::Nominal(_) => printable_value(t, program),
                    t => is_word(t),
                })
            }))
}

/// A scalar or an enum.
fn is_word(ty: &Ty) -> bool {
    matches!(ty, Ty::TypedAddress(_) | Ty::Scalar(_))
        || matches!(ty, Ty::Nominal(id) if id.kind == NominalKind::Enum)
}

fn printable_member(ty: &Ty, program: &Program) -> bool {
    match ty {
        Ty::Option(inner) => is_word(inner),
        // A nested `Vec` of words copies to storage element by element; a
        // `Vec` of records is committed by pushing each record.
        Ty::Vec(inner) => {
            is_word(inner)
                || matches!(&**inner, Ty::Vec(_)) && printable_member(inner, program)
                || matches!(&**inner, Ty::Nominal(id) if id.kind == NominalKind::Record) && printable_member(inner, program)
        }
        Ty::Nominal(id) if id.kind == NominalKind::Record => ScopedTypes::new(program, id.scope.clone())
            .record_fields(id)
            .is_some_and(|fs| {
                fs.iter().all(|(_, t)| match t {
                    Ty::Vec(inner) | Ty::Option(inner) => is_word(inner),
                    Ty::Nominal(n) if n.kind == NominalKind::Record => printable_member(t, program),
                    t => is_word(t),
                })
            }),
        t => is_word(t),
    }
}

/// Whether the reply word `w` (a `uint256`) is a valid ABI encoding of `ty`,
/// or `None` when every word is. Only the static scalars E34 admits.
fn reply_word_fits(ty: &Ty, w: &str) -> Option<String> {
    match ty {
        Ty::Scalar(Scalar::Bool) => Some(format!("{w} <= 1")),
        Ty::Scalar(Scalar::UInt(n)) if *n < 256 => Some(format!("{w} >> {n} == 0")),
        Ty::Scalar(Scalar::UInt(_) | Scalar::Usize | Scalar::Pubkey) => None,
        Ty::Scalar(Scalar::Address) | Ty::TypedAddress(_) => Some(format!("{w} >> 160 == 0")),
        Ty::Scalar(Scalar::Int(n)) if *n < 256 => {
            Some(format!("int256({w}) == int256(int{n}(int256({w})))"))
        }
        Ty::Scalar(Scalar::Int(_)) => None,
        Ty::Scalar(Scalar::BytesN(n)) if *n < 32 => Some(format!("{w} << {} == 0", 8 * u32::from(*n))),
        Ty::Scalar(Scalar::BytesN(_)) => None,
        _ => panic!("E34 admits only static scalar replies under `on revert`, not `{ty}`"),
    }
}

/// The value of type `ty` (Solidity spelling `sol`) that the checked reply word `w` encodes.
fn reply_from_word(ty: &Ty, w: &str, sol: &str) -> String {
    match ty {
        Ty::Scalar(Scalar::Bool) => format!("({w} == 1)"),
        Ty::Scalar(Scalar::UInt(_) | Scalar::Usize) => format!("{sol}({w})"),
        Ty::Scalar(Scalar::Int(_)) => format!("{sol}(int256({w}))"),
        Ty::Scalar(Scalar::Address) | Ty::TypedAddress(_) => format!("address(uint160({w}))"),
        Ty::Scalar(Scalar::BytesN(_) | Scalar::Pubkey) => format!("{sol}(bytes32({w}))"),
        _ => panic!("E34 admits only static scalar replies under `on revert`, not `{ty}`"),
    }
}

fn printable_throw(t: &ThrowTarget, ok: &impl Fn(&TExpr) -> bool) -> bool {
    match t {
        ThrowTarget::Code(_) => true,
        ThrowTarget::Custom { args, .. } => args.iter().all(ok),
    }
}

/// `action` admits `^m` on a storage map, which after the commit is storage
/// itself.
fn printable_expr(e: &TExpr, entity: &str, action: bool, ctx: &EvmCtx) -> bool {
    let read = map_read_bases(e, entity, ctx);
    !e.any(&mut |n| match &n.kind {
        // `none` of an `Option` whose payload is a record, enum or tuple has
        // no default payload to print (X01).
        TExprKind::None => !matches!(&n.ty, Ty::Option(inner) if has_default_payload(inner)),
        TExprKind::Msg(f) => sol_msg_field(f).is_none(),
        TExprKind::Sys(f) => sol_sys_field(f).is_none(),
        TExprKind::State { version, .. } => {
            matches!(n.ty, Ty::Map(..))
                && (!read.contains(&n.id) || *version == StateVersion::Committed && !action)
        }
        TExprKind::MapContains(m, _) => match &m.kind {
            TExprKind::State { .. } => false,
            TExprKind::MapRead(base, _) => !matches!(base.kind, TExprKind::State { .. }),
            _ => true,
        },
        TExprKind::Call(Callee::Pure(f), args) => {
            let inner = |a: &TExpr| {
                matches!(&a.kind, TExprKind::MapRead(base, _)
                    if matches!(base.kind, TExprKind::State { .. }))
            };
            let state = |a: &TExpr| matches!(a.kind, TExprKind::State { .. });
            let lib = f.library.as_deref();
            ctx.lookup_pure_fn_exists_params(&f.name, lib)
                .unwrap_or_default()
                .iter()
                .any(|(i, _)| !state(&args[*i]) && !inner(&args[*i]))
                || ctx
                    .lookup_pure_fn_keys_params(&f.name, lib)
                    .unwrap_or_default()
                    .iter()
                    .chain(&ctx.lookup_pure_fn_inner_exists_params(&f.name, lib).unwrap_or_default())
                    .any(|(i, _)| !state(&args[*i]))
        }
        _ => false,
    })
}

/// Types [`Printer::default`] prints a zero value of.
fn has_default_payload(ty: &Ty) -> bool {
    match ty {
        Ty::Scalar(_) | Ty::TypedAddress(_) | Ty::Vec(_) => true,
        Ty::Option(t) => has_default_payload(t),
        Ty::Nominal(_) | Ty::Map(..) | Ty::Tuple(_) => false,
    }
}

/// The storage maps a route reads in place: `m[k]`, `m.exists(k)`, or an
/// argument of a pure function, whose parameter is the same `mapping storage`
/// (with the `_exists` companion and the key array it needs).
fn map_read_bases(e: &TExpr, entity: &str, ctx: &EvmCtx) -> HashSet<ExprId> {
    let mut ids = HashSet::new();
    e.any(&mut |n| {
        match &n.kind {
            TExprKind::MapRead(m, _) | TExprKind::MapKeys(m) if matches!(m.kind, TExprKind::State { .. }) => {
                ids.insert(m.id);
            }
            TExprKind::Call(Callee::Builtin(BuiltinId::Len), args)
                if matches!(args[0].kind, TExprKind::State { .. }) && matches!(args[0].ty, Ty::Map(..)) =>
            {
                ids.insert(args[0].id);
            }
            TExprKind::Fold(f) => {
                if let Iter::Keys(m) | Iter::Values(m) | Iter::Entries(m) = &f.iter {
                    ids.insert(m.id);
                }
            }
            TExprKind::Collect(c) => {
                if let Iter::Keys(m) | Iter::Values(m) | Iter::Entries(m) = &c.iter {
                    ids.insert(m.id);
                }
            }
            TExprKind::MapContains(m, _) => {
                if let TExprKind::State { member, .. } = &m.kind {
                    if ctx.member_has_exists_sidecar(entity, member) {
                        ids.insert(m.id);
                    }
                }
            }
            TExprKind::Call(Callee::Pure(f), args) => {
                let exists = ctx
                    .lookup_pure_fn_exists_params(&f.name, f.library.as_deref())
                    .unwrap_or_default();
                for (i, a) in args.iter().enumerate() {
                    if let TExprKind::State { member, .. } = &a.kind {
                        if !exists.iter().any(|(j, _)| *j == i)
                            || ctx.member_has_exists_sidecar(entity, member)
                        {
                            ids.insert(a.id);
                        }
                    }
                }
            }
            _ => {}
        }
        false
    });
    ids
}

struct ActionUnit<'a, F> {
    ok: &'a F,
    entity: &'a str,
    identity: &'a [String],
    bindings: &'a [Binding],
}

impl<F: Fn(&TExpr) -> bool> ActionUnit<'_, F> {
    fn actions(&self, actions: &[Action]) -> Result<(), &'static str> {
        let ok = self.ok;
        for a in actions {
            let fine = match a {
                Action::Let(_, e) => !matches!(e.ty, Ty::Map(..)) && ok(e),
                Action::LetSome(_, e) | Action::LetNone(e) => ok(e),
                Action::Note(_) | Action::PlatformEffect(_) => true,
                Action::Upgrade { target, operand, .. } => ok(target) && ok(operand),
                Action::If(c, t, f) => {
                    if !ok(c) {
                        return Err("action expression");
                    }
                    self.actions(t)?;
                    self.actions(f)?;
                    true
                }
                Action::Return(vs) => vs.iter().all(ok),
                Action::Throw(t) => printable_throw(t, ok),
                Action::Emit { args, .. } => args.iter().all(ok),
                Action::Send {
                    message,
                    args,
                    dest,
                    value,
                    data,
                    on_revert,
                } => {
                    self.message(message.as_ref().map(|(_, t)| t), args, dest)?;
                    args.iter().chain([dest]).chain(value).chain(data).all(ok)
                        && on_revert.as_ref().is_none_or(|t| printable_throw(t, ok))
                }
                Action::Capture {
                    binding,
                    target,
                    args,
                    dest,
                    value,
                    on_revert,
                    ..
                } => {
                    if !printable_binding(&self.bindings[binding.0 as usize].ty) {
                        return Err("tuple capture");
                    }
                    self.message(Some(target), args, dest)?;
                    args.iter().chain([dest]).chain(value).all(ok)
                        && on_revert.as_ref().is_none_or(|t| printable_throw(t, ok))
                }
                Action::For(_, it, body) => {
                    let fine = match it {
                        Iter::Range(lo, hi) => ok(lo) && ok(hi),
                        // A storage collection is copied before the first iteration.
                        Iter::Vec(xs) => ok(xs),
                        Iter::Keys(_) | Iter::Values(_) | Iter::Entries(_) => true,
                    };
                    if !fine {
                        return Err("for iterator");
                    }
                    self.actions(body)?;
                    true
                }
                Action::Deploy { args, value, .. } => args.iter().chain(value).all(ok),
                Action::CallRoute { args, .. } => args.iter().all(ok),
            };
            if !fine {
                return Err("action expression");
            }
        }
        Ok(())
    }

    fn message(
        &self,
        target: Option<&MessageTarget>,
        args: &[TExpr],
        dest: &TExpr,
    ) -> Result<(), &'static str> {
        match (target, &dest.kind) {
            (Some(MessageTarget::Untyped), _) if !args.iter().all(|a| abi_scalar(&a.ty)) => {
                Err("untyped message argument")
            }
            _ if !args.iter().all(|a| printable_slot(&a.ty)) => Err("tuple message argument"),
            _ => Ok(()),
        }
    }
}

/// The entry a self-send reaches a private route through (EVA-09).
pub(crate) fn cam_self_caller_name(route_name: &str) -> String {
    format!("_camSelfCall_{}", sol_sanitize_ident(route_name))
}

/// `args` are this contract's own identity members, in order.
fn own_identity(identity: &[String], args: &[TExpr]) -> bool {
    args.len() == identity.len()
        && args.iter().zip(identity).all(|(a, m)| {
            matches!(&a.kind, TExprKind::State { member, .. } if member == m)
        })
}

/// A type whose Solidity name is its ABI name in a function signature.
fn abi_scalar(ty: &Ty) -> bool {
    matches!(ty, Ty::Scalar(_) | Ty::TypedAddress(_))
}

/// Storage companions of a `HashMap` member (EVM-13).
#[derive(Debug, Clone, Copy, Default)]
pub(crate) struct MapLayout {
    /// `m_exists[k]`, read by `.exists(k)`.
    pub exists: bool,
    /// `m_keys` / `m_keys_index`, for iteration.
    pub iterated: bool,
    /// `m_inner_exists[k][j]` of a two-level map.
    pub inner_exists: bool,
}

/// The spelling of source name `name` that no visible name takes: the
/// keyword-escaped name, or that name with the first free numeric suffix.
fn free_spelling(name: &str, visible: impl Fn(&str) -> bool) -> String {
    let base = sol_sanitize_ident(name);
    if !visible(&base) && !base.starts_with("_cam_tmp") {
        return base;
    }
    (1..)
        .map(|n| format!("{base}_{n}"))
        .find(|c| !visible(c))
        .expect("unbounded candidates")
}

/// The Solidity names of a route's parameters, in order. Members are visible
/// in the route, so a parameter never takes a member's name, and an escaped
/// keyword never takes another parameter's name. The function signature and
/// the body printer both take their names from here.
pub(crate) fn route_param_names<'a>(
    members: &[String],
    params: impl IntoIterator<Item = &'a str>,
) -> Vec<String> {
    let mut taken: Vec<String> = members.to_vec();
    params
        .into_iter()
        .map(|p| {
            let name = free_spelling(p, |c| taken.iter().any(|t| t == c));
            taken.push(name.clone());
            name
        })
        .collect()
}

/// Distinct names for one Solidity parameter list: each preferred spelling,
/// or that spelling with the first free numeric suffix when `taken` or an
/// earlier parameter already has it.
pub(crate) fn distinct_names(taken: &[String], preferred: impl IntoIterator<Item = String>) -> Vec<String> {
    let mut taken: Vec<String> = taken.to_vec();
    preferred
        .into_iter()
        .map(|base| {
            let name = if taken.contains(&base) {
                (1..).map(|n| format!("{base}_{n}")).find(|c| !taken.contains(c)).expect("unbounded candidates")
            } else {
                base
            };
            taken.push(name.clone());
            name
        })
        .collect()
}

/// What the route printer needs of the entity a route belongs to.
#[derive(Clone)]
pub(crate) struct RouteLayout<'a> {
    pub program: &'a Program,
    pub entity: &'a Entity,
    /// Member names, which locals must not shadow.
    pub members: Vec<String>,
    /// Identity members, in declaration order.
    pub identity: Vec<String>,
    pub maps: HashMap<String, MapLayout>,
    /// Private routes, which a self-send reaches through `_camSelfCall_<r>`.
    pub private: HashSet<String>,
}

/// The statements of a route the checked printer owns (see
/// [`checked_route_printable`]), indented for a contract function body.
pub(crate) fn gen_checked_route_body(
    r: &CheckedRoute,
    layout: RouteLayout<'_>,
    total_fns: &HashSet<PureFnRef>,
    ctx: &EvmCtx,
    scratch: &RefCell<EmitScratch>,
) -> String {
    let entity = layout.entity;
    let mut p = Printer {
        bindings: &r.bindings,
        total_fns,
        scopes: vec![layout.members.clone()],
        route: Some(RouteFrame {
            entity: r.entity.clone(),
            committed: HashSet::new(),
            written: false,
            layout,
            loops: HashMap::new(),
        }),
        hoist: None,
        outer: HashSet::new(),
        sidecars: HashMap::new(),
        inner_sidecars: HashMap::new(),
        key_arrays: HashMap::new(),
        ctx,
        scratch,
        values: vec![None; r.bindings.len()],
        predeclared: HashSet::new(),
        subst: HashMap::new(),
        tmp: 0,
        lines: Vec::new(),
        depth: 0,
        harness: None,
        macros: Some(&r.macro_roots),
        skip_root: None,
        contract: None,
    };
    let names = route_param_names(
        &p.route_frame().layout.members,
        r.params.iter().map(|id| r.bindings[id.0 as usize].name.as_str()),
    );
    for (id, name) in r.params.iter().zip(names) {
        p.scopes.last_mut().unwrap().push(name.clone());
        p.values[id.0 as usize] = Some(V::One(name));
    }
    p.guards(&r.guards);
    p.outer.extend(r.params.iter().copied());
    let mut cross: Vec<BindingId> = cross_phase_bindings(r)
        .expect("checked printer: route not printable")
        .into_iter()
        .collect();
    for phase in &r.phases {
        branch_captures(&phase.actions, false, &mut cross);
    }
    cross.sort_by_key(|id| id.0);
    cross.dedup();
    for id in cross {
        let binding = &r.bindings[id.0 as usize];
        let value = match &binding.ty {
            // A captured tuple: one local per element.
            Ty::Tuple(ts) => V::Many(
                ts.iter()
                    .enumerate()
                    .map(|(i, t)| {
                        let name = p.fresh(&format!("{}_{i}", binding.name));
                        let d = p.decl(t);
                        p.emit(format!("{d} {name};"));
                        V::One(name)
                    })
                    .collect(),
            ),
            ty => {
                let name = p.fresh(&binding.name);
                let d = p.decl(ty);
                p.emit(format!("{d} {name};"));
                V::One(name)
            }
        };
        p.values[id.0 as usize] = Some(value);
        p.predeclared.insert(id);
    }
    let mutable = mutable_members(entity);
    let blocks = r.phases.len() > 1 || r.phases[0].name.is_some();
    for (i, phase) in r.phases.iter().enumerate() {
        let snapshots =
            phase_snapshots(r, i, &mutable, total_fns).expect("checked printer: route not printable");
        if !blocks {
            p.phase(&r.params, phase, snapshots);
            continue;
        }
        if i > 0 {
            p.emit(String::new());
        }
        p.emit(format!("// Phase: {}", phase.name.as_deref().unwrap_or("main")));
        let (lines, ()) = p.block(|p| p.phase(&r.params, phase, snapshots));
        p.emit("{".to_owned());
        p.lines.extend(lines);
        p.emit("}".to_owned());
        p.outer.extend(p.predeclared.iter().copied());
    }
    let mut out = String::new();
    for (depth, line) in &p.lines {
        if !line.is_empty() {
            out.push_str(&"    ".repeat(depth + 2));
            out.push_str(line);
        }
        out.push('\n');
    }
    out
}

impl Printer<'_> {
    /// A phase: its guards, the transforms computing `next_<m>`, the entry
    /// snapshots its actions read, the commit, then the actions (C28, C29).
    /// The transforms `deferred_transform` keeps out of the phase's first
    /// pass: computed from committed storage, then committed themselves.
    fn deferred_transforms(&mut self, phase: &CheckedPhase) {
        for t in phase.transforms.iter().filter(|t| deferred_map(t, phase)) {
            let Update::Map(ops) = &t.update else { unreachable!() };
            let mut commits = Vec::new();
            self.hoist = Some(Hoist { decls: Vec::new() });
            let (lines, ()) = self.block(|p| p.map_ops(&t.member, ops, &[], &t.ty, &mut commits));
            for d in self.hoist.take().unwrap().decls {
                self.emit(d);
            }
            if !lines.is_empty() {
                self.emit("{".to_owned());
                self.lines.extend(lines);
                self.emit("}".to_owned());
            }
            self.commits(commits);
        }
        let mut commits = Vec::new();
        for t in &phase.transforms {
            let Some(e) = deferred_transform(t) else { continue };
            let (lines, v) = self.block(|p| p.expr(e).one());
            let d = self.decl(&e.ty);
            let (local, commit) = match &t.update {
                Update::Push(_) => {
                    let n = format!("pushed_{}", t.member);
                    let c = format!("{}.push({n});", t.member);
                    (n, c)
                }
                _ => {
                    let n = format!("next_{}", t.member);
                    let c = self.value_commit(&t.member, &n, &e.ty);
                    (n, c)
                }
            };
            if lines.is_empty() {
                self.emit(format!("{d} {local} = {v};"));
            } else {
                self.emit(format!("{d} {local};"));
                self.emit("{".to_owned());
                self.lines.extend(lines);
                self.lines.push((self.depth + 1, format!("{local} = {v};")));
                self.emit("}".to_owned());
            }
            commits.push(Commit::Line(commit));
            if matches!(t.update, Update::Value(_)) {
                self.route.as_mut().unwrap().committed.insert(t.member.clone());
            }
        }
        if !commits.is_empty() {
            self.commits(commits);
        }
    }

    fn phase<'r>(&mut self, params: &[BindingId], phase: &'r CheckedPhase, snapshots: Snapshots<'r>) {
        let p = self;
        p.route.as_mut().unwrap().committed.clear();
        p.route.as_mut().unwrap().written = false;
        p.guards(&phase.guards);
        let mut commits = Vec::new();
    for t in &phase.transforms {
        for (b, id) in t.params.iter().zip(params) {
            if let Binder::Bind(own) = b {
                p.values[own.0 as usize] = p.values[id.0 as usize].clone();
                p.outer.insert(*own);
            }
        }
        if deferred_transform(t).is_some() || deferred_map(t, phase) {
            continue;
        }
        if let Some(member) = cleared_vec(t) {
            commits.push(Commit::Line(format!("delete {member};")));
            continue;
        }
        // Each transform computes in its own block, so only the values the
        // commit reads stay on the stack.
        match &t.update {
            Update::Value(e) => {
                let (lines, v) = p.block(|p| p.expr(e).one());
                let d = p.decl(&e.ty);
                let next = format!("next_{}", t.member);
                if lines.is_empty() {
                    p.emit(format!("{d} {next} = {v};"));
                } else {
                    p.emit(format!("{d} {next};"));
                    p.emit("{".to_owned());
                    p.lines.extend(lines);
                    p.lines.push((p.depth + 1, format!("{next} = {v};")));
                    p.emit("}".to_owned());
                }
                commits.push(Commit::Line(p.value_commit(&t.member, &next, &e.ty)));
                p.route.as_mut().unwrap().committed.insert(t.member.clone());
            }
            Update::Push(e) => {
                let (lines, v) = p.block(|p| p.expr(e).one());
                let d = p.decl(&e.ty);
                let pushed = format!("pushed_{}", t.member);
                if lines.is_empty() {
                    p.emit(format!("{d} {pushed} = {v};"));
                } else {
                    p.emit(format!("{d} {pushed};"));
                    p.emit("{".to_owned());
                    p.lines.extend(lines);
                    p.lines.push((p.depth + 1, format!("{pushed} = {v};")));
                    p.emit("}".to_owned());
                }
                commits.push(Commit::Line(format!("{}.push({pushed});", t.member)));
            }
            Update::Map(ops) => {
                p.hoist = Some(Hoist { decls: Vec::new() });
                let (lines, ()) = p.block(|p| p.map_ops(&t.member, ops, &[], &t.ty, &mut commits));
                for d in p.hoist.take().unwrap().decls {
                    p.emit(d);
                }
                if !lines.is_empty() {
                    p.emit("{".to_owned());
                    p.lines.extend(lines);
                    p.emit("}".to_owned());
                }
            }
        }
    }
    for (member, ty, ids) in snapshots.entry {
        let n = p.fresh(&format!("_entry_{member}"));
        let d = p.decl(&ty);
        p.emit(format!("{d} {n} = {member};"));
        p.subst.extend(ids.into_iter().map(|id| (id, n.clone())));
    }
    let mut taken: HashMap<String, String> = HashMap::new();
    for e in snapshots.hoisted {
        let v = p.expr(e).one();
        let n = match taken.get(&v) {
            Some(n) => n.clone(),
            None => {
                let n = p.fresh("_entry");
                let d = p.decl(&e.ty);
                p.emit(format!("{d} {n} = {v};"));
                taken.insert(v, n.clone());
                n
            }
        };
        p.subst.insert(e.id, n);
    }
    let mut loops = HashMap::new();
    for l in snapshots.loops {
        loops.insert(l.at, p.loop_pass(&l));
    }
    p.route.as_mut().unwrap().loops = loops;
    if !commits.is_empty() {
        if !p.lines.is_empty() {
            p.emit(String::new());
        }
        p.commits(commits);
    }
    p.deferred_transforms(phase);
    p.actions(&phase.actions);
    }
}

/// The first write of a top-level key flips its existence flag and, when the
/// map is iterated, appends the key to the index array (EVM-13).
fn mark_present(member: &str, layout: MapLayout, k: &str, out: &mut Vec<Commit>) {
    if !layout.exists {
        return;
    }
    out.push(Commit::Line(format!("if (!{member}_exists[{k}]) {{")));
    if layout.iterated {
        out.push(Commit::Line(format!("    {member}_keys_index[{k}] = {member}_keys.length;")));
        out.push(Commit::Line(format!("    {member}_keys.push({k});")));
    }
    out.push(Commit::Line(format!("    {member}_exists[{k}] = true;")));
    out.push(Commit::Line("}".to_owned()));
}

/// A storage write of a phase's commit, printed after every value it uses.
enum Commit {
    Line(String),
    If(String, Vec<Commit>, Option<Vec<Commit>>),
}

/// The operands of a map transform, declared ahead of the block that
/// computes them so the commit after it can read them.
struct Hoist {
    decls: Vec<String>,
}

#[derive(Debug, Clone)]
enum V {
    One(String),
    Many(Vec<V>),
}

impl V {
    fn one(self) -> String {
        match self {
            V::One(s) => s,
            V::Many(_) => panic!("checked printer: tuple value in a scalar position"),
        }
    }
}

enum Subject {
    Value(String),
    /// `std::str::parse_*`: the helper's success flag and raw value.
    Parse {
        ok: String,
        raw: String,
        raw_ty: Ty,
    },
}

struct Branch {
    cond: Option<String>,
    lines: Vec<(usize, String)>,
    value: V,
}

struct Printer<'a> {
    bindings: &'a [Binding],
    /// Pure functions that cannot fail: calls to them need no evaluation order.
    total_fns: &'a HashSet<PureFnRef>,
    route: Option<RouteFrame<'a>>,
    hoist: Option<Hoist>,
    /// Route parameters, which keep their value through the commit.
    outer: HashSet<BindingId>,
    /// `<p>_exists` companions of storage map parameters.
    sidecars: HashMap<BindingId, String>,
    /// `_inner_exists` companions of two-level map parameters.
    inner_sidecars: HashMap<BindingId, String>,
    /// The key array passed with a map parameter whose keys are iterated.
    key_arrays: HashMap<BindingId, String>,
    ctx: &'a EvmCtx,
    scratch: &'a RefCell<EmitScratch>,
    values: Vec<Option<V>>,
    /// Bindings declared before the first phase and assigned where bound.
    predeclared: HashSet<BindingId>,
    /// Reads a phase's actions take from a snapshot taken before the commit.
    subst: HashMap<ExprId, String>,
    /// Names visible from the current block, innermost last.
    scopes: Vec<Vec<String>>,
    tmp: usize,
    lines: Vec<(usize, String)>,
    depth: usize,
    /// Printing a specification expression in a Foundry test contract.
    harness: Option<&'a HarnessFrame>,
    /// A route's `@macro` expansion roots: before the commit a call to one
    /// prints as a call to an internal function (see `outlined_macro`).
    macros: Option<&'a HashMap<ExprId, crate::ir::checked::MacroRoot>>,
    /// The body of the macro function being printed: never outlined itself.
    skip_root: Option<ExprId>,
    /// The entity whose contract a closed expression is printed in.
    contract: Option<&'a Entity>,
}

/// What a route body adds to the printer: the entity whose members and
/// constants it reads, and the members whose committed value is in `next_<m>`.
struct RouteFrame<'a> {
    entity: String,
    committed: HashSet<String>,
    /// The phase has written storage: its member reads now need snapshots.
    written: bool,
    layout: RouteLayout<'a>,
    /// The phase's [`LoopSnap`]s, printed, by their loop's address.
    loops: HashMap<usize, LoopPrinted>,
}

fn int_sol(bits: u16, signed: bool) -> String {
    format!("{}int{bits}", if signed { "" } else { "u" })
}

fn int_of(ty: &Ty) -> (u16, bool) {
    ty.integer(Domain::Evm)
        .unwrap_or_else(|| panic!("checked printer: `{ty}` is not an integer"))
}

/// `(x)` → `x` when the outer parentheses enclose the whole text.
fn unparen(s: &str) -> &str {
    let Some(inner) = s.strip_prefix('(').and_then(|r| r.strip_suffix(')')) else {
        return s;
    };
    let mut depth = 0i32;
    for c in inner.chars() {
        match c {
            '(' => depth += 1,
            ')' => depth -= 1,
            _ => {}
        }
        if depth < 0 {
            return s;
        }
    }
    inner
}

fn math_name(m: MathFn) -> &'static str {
    match m {
        MathFn::Min => "min",
        MathFn::Max => "max",
        MathFn::Clamp => "clamp",
        MathFn::MulDiv => "muldiv",
        MathFn::MulDivMod => "muldivmod",
        MathFn::DivC => "divc",
        MathFn::DivR => "divr",
        MathFn::DivMod => "divmod",
        MathFn::MinMax => "minmax",
        MathFn::Abs => "abs",
        MathFn::Sign => "sign",
        MathFn::Pow => "pow",
        MathFn::ModPow2 => "modpow2",
    }
}

impl Printer<'_> {
    // --- types ---

    fn base(&self, ty: &Ty) -> String {
        match ty {
            Ty::Scalar(s) => match s {
                Scalar::Bool => "bool".into(),
                Scalar::UInt(n) => int_sol(*n, false),
                Scalar::Int(n) => int_sol(*n, true),
                Scalar::Usize => "uint256".into(),
                Scalar::Address => "address".into(),
                Scalar::Pubkey => "bytes32".into(),
                Scalar::String => "string".into(),
                Scalar::Bytes => "bytes".into(),
                Scalar::BytesN(n) => format!("bytes{n}"),
            },
            Ty::TypedAddress(_) => "address".into(),
            Ty::Nominal(id) => self.nominal(id),
            Ty::Vec(t) => format!("{}[]", self.base(t)),
            Ty::Option(t) => self.option_name(t),
            Ty::Map(k, v) => format!("mapping({} => {})", self.base(k), self.base(v)),
            Ty::Tuple(_) => panic!("checked printer: `{ty}` has no Solidity memory type"),
        }
    }

    /// A record or enum name. In a test contract an entity's own types are
    /// `Entity.Name`; inside the contract they are bare.
    fn nominal(&self, id: &crate::ir::ty::NominalTypeId) -> String {
        format!("{}{}", self.qualifier(id), id.name)
    }

    /// `Entity.` where [`Self::nominal`] qualifies the name, else nothing.
    fn qualifier(&self, id: &crate::ir::ty::NominalTypeId) -> String {
        match &id.scope {
            crate::ir::ty::DeclarationScope::Entity(entity)
                if self.harness.is_some()
                    || self.ctx.test_harness
                    // Another entity's record (a peer's return): its own
                    // contract declares it, and a record of the same name
                    // here would shadow it.
                    || self.route.as_ref().is_some_and(|r| &r.entity != entity) =>
            {
                format!("{entity}.")
            }
            crate::ir::ty::DeclarationScope::Entity(_) => String::new(),
            _ if self.contract().is_some_and(|e| is_own_sol_type(e, &id.name)) => FILE_ALIAS.to_owned(),
            _ => String::new(),
        }
    }

    /// The entity whose contract the code is printed in: its own types hide
    /// the program's.
    fn contract(&self) -> Option<&Entity> {
        if self.harness.is_some() || self.ctx.test_harness {
            return None;
        }
        self.route.as_ref().map(|f| f.layout.entity).or(self.contract)
    }

    fn is_reference(&self, ty: &Ty) -> bool {
        match ty {
            Ty::Scalar(Scalar::String | Scalar::Bytes) | Ty::Vec(_) | Ty::Option(_) => true,
            Ty::Nominal(id) => match id.kind {
                NominalKind::Record => true,
                NominalKind::Enum => self.payload_enum(id),
            },
            _ => false,
        }
    }

    fn decl(&self, ty: &Ty) -> String {
        let base = self.base(ty);
        if matches!(ty, Ty::Map(..)) {
            format!("{base} storage")
        } else if self.is_reference(ty) {
            format!("{base} memory")
        } else {
            base
        }
    }

    fn payload_enum(&self, id: &crate::ir::ty::NominalTypeId) -> bool {
        self.ctx
            .enum_of(id)
            .is_some_and(|d| is_payload_enum(&d))
    }

    /// `option_type_ident` over checked types.
    fn ident(&self, ty: &Ty) -> String {
        match ty {
            Ty::Option(t) => format!("Option_{}", self.ident(t)),
            Ty::Nominal(id) => id.name.clone(),
            Ty::Vec(t) => format!("{}_arr", self.ident(t)),
            Ty::Map(k, v) => format!("Map_{}_{}", self.ident(k), self.ident(v)),
            Ty::Tuple(ts) => format!(
                "Tup_{}",
                ts.iter()
                    .map(|t| self.ident(t))
                    .collect::<Vec<_>>()
                    .join("_")
            ),
            t => self.base(t),
        }
    }

    /// The carrier of `Option<inner>`, qualified like the declared type its
    /// payload is built from: both live in one scope.
    fn option_name(&self, inner: &Ty) -> String {
        let mut root = inner;
        while let Ty::Option(t) | Ty::Vec(t) = root {
            root = t;
        }
        let qualifier = match root {
            Ty::Nominal(id) => self.qualifier(id),
            _ => String::new(),
        };
        format!("{qualifier}Option_{}", self.ident(inner))
    }

    /// `member = next;`. Solidity cannot copy a memory array of structs into
    /// storage: a `Vec` of records is cleared and refilled one record at a time,
    /// also inside a record.
    fn value_commit(&self, member: &str, next: &str, ty: &Ty) -> String {
        let index = format!("_cam_i_{member}");
        match ty {
            Ty::Vec(inner) if matches!(&**inner, Ty::Nominal(id) if id.kind == NominalKind::Record) => {
                refill(member, next, &index)
            }
            Ty::Nominal(id) => {
                store_in_pieces(member, next, self.scope_of(id), &Type::Simple(id.name.clone()), self.ctx, &index)
            }
            _ => format!("{member} = {next};"),
        }
    }

    /// The records and enums declared next to `id`.
    fn scope_of(&self, id: &crate::ir::ty::NominalTypeId) -> &Entity {
        match &id.scope {
            crate::ir::ty::DeclarationScope::Entity(e) => self.ctx.entity_types(e),
            _ => None,
        }
        .unwrap_or_else(|| self.ctx.program_types())
    }

    /// `abi.encode` / `abi.encodePacked` operands: a literal has no type of
    /// its own there, so it is converted to its checked type.
    fn encode_operands(&self, args: &[TExpr], printed: &[String]) -> String {
        args.iter()
            .zip(printed)
            .map(|(arg, p)| {
                let literal = !p.is_empty()
                    && (p.bytes().all(|b| b.is_ascii_digit())
                        || (p.starts_with("0x") && p.len() > 2 && p[2..].bytes().all(|b| b.is_ascii_hexdigit())));
                if literal {
                    format!("{}({p})", self.decl(&arg.ty))
                } else {
                    p.clone()
                }
            })
            .collect::<Vec<_>>()
            .join(", ")
    }

    fn none_literal(&self, inner: &Ty) -> String {
        let name = self.option_name(inner);
        format!(
            "{name}({{ tag: {name}_Tag.None, some_0: {} }})",
            self.default(inner)
        )
    }

    fn default(&self, ty: &Ty) -> String {
        match ty {
            Ty::Scalar(Scalar::Bool) => "false".into(),
            Ty::Scalar(Scalar::Address) | Ty::TypedAddress(_) => "address(0)".into(),
            Ty::Scalar(Scalar::String | Scalar::Bytes) => "\"\"".into(),
            Ty::Scalar(Scalar::Pubkey | Scalar::BytesN(_)) => format!("{}(0)", self.base(ty)),
            Ty::Scalar(_) => "0".into(),
            Ty::Option(t) => self.none_literal(t),
            Ty::Vec(t) => format!("new {}[](0)", self.base(t)),
            Ty::Nominal(id) => {
                let names = Naming { own: &self.qualifier(id), inside: self.contract() };
                zero_value(self.scope_of(id), &Type::Simple(id.name.clone()), self.ctx, names)
            }
            _ => panic!("checked printer: no default value of `{ty}` for `none`"),
        }
    }

    // --- names and statements ---

    fn visible(&self, name: &str) -> bool {
        self.scopes.iter().any(|s| s.iter().any(|n| n == name))
    }

    /// The source name, with a suffix only when it collides with a visible one.
    fn fresh(&mut self, name: &str) -> String {
        let name = free_spelling(name, |c| self.visible(c));
        self.scopes.last_mut().unwrap().push(name.clone());
        name
    }

    fn temp(&mut self) -> String {
        let name = format!("_cam_tmp{}", self.tmp);
        self.tmp += 1;
        name
    }

    fn emit(&mut self, line: String) {
        self.lines.push((self.depth, line));
    }

    fn route_frame(&self) -> &RouteFrame<'_> {
        self.route
            .as_ref()
            .expect("checked printer: a route-only node in a pure function")
    }

    // --- route statements ---

    /// A map-write operand, completed before the commit: a parameter, a
    /// literal or a call-context field keeps its value until then, anything
    /// else is read into a local declared ahead of the transform's block.
    fn operand(&mut self, e: &TExpr) -> String {
        let v = self.expr(e).one();
        match e.kind {
            TExprKind::Local(id) if self.outer.contains(&id) => v,
            TExprKind::Msg(_) => v,
            TExprKind::Sys(ref f) if f != "balance" => v,
            TExprKind::Int { .. }
            | TExprKind::Bool(_)
            | TExprKind::Const { .. }
            | TExprKind::EntityConst { .. } => v,
            _ => self.local(&e.ty, v),
        }
    }

    fn local(&mut self, ty: &Ty, v: String) -> String {
        let t = self.temp();
        let d = self.decl(ty);
        match &mut self.hoist {
            Some(h) => {
                h.decls.push(format!("{d} {t};"));
                self.emit(format!("{t} = {v};"));
            }
            None => self.emit(format!("{d} {t} = {v};")),
        }
        t
    }

    fn map_ops(
        &mut self,
        member: &str,
        ops: &[StorageOp<TExpr, Binder>],
        path: &[String],
        level: &Ty,
        out: &mut Vec<Commit>,
    ) {
        let Ty::Map(kt, vt) = level else {
            panic!("checked printer: map operation on `{level}`")
        };
        let layout = self.route_frame().layout.maps[member];
        let prefix: String = path.iter().map(|k| format!("[{k}]")).collect();
        for op in ops {
            match op {
                StorageOp::MapInsert(_, k, v) | StorageOp::MapUpdate(_, k, v) => {
                    let k = self.operand(k);
                    let v = self.operand(v);
                    if path.is_empty() {
                        mark_present(member, layout, &k, out);
                    }
                    out.push(Commit::Line(format!("{member}{prefix}[{k}] = {v};")));
                    if path.len() == 1 && layout.inner_exists {
                        out.push(Commit::Line(format!(
                            "{member}_inner_exists{prefix}[{k}] = true;"
                        )));
                    }
                }
                StorageOp::MapRemove(_, k) => {
                    let k = self.operand(k);
                    if !path.is_empty() {
                        if path.len() == 1 && layout.inner_exists {
                            out.push(Commit::Line(format!(
                                "delete {member}_inner_exists{prefix}[{k}];"
                            )));
                        }
                    } else if layout.iterated {
                        let (idx, last, last_key) = (self.temp(), self.temp(), self.temp());
                        let k_ty = self.base(kt);
                        for l in [
                            format!("if ({member}_exists[{k}]) {{"),
                            format!("    uint256 {idx} = {member}_keys_index[{k}];"),
                            format!("    uint256 {last} = {member}_keys.length - 1;"),
                            format!("    if ({idx} != {last}) {{"),
                            format!("        {k_ty} {last_key} = {member}_keys[{last}];"),
                            format!("        {member}_keys[{idx}] = {last_key};"),
                            format!("        {member}_keys_index[{last_key}] = {idx};"),
                            "    }".to_owned(),
                            format!("    {member}_keys.pop();"),
                            format!("    delete {member}_keys_index[{k}];"),
                            format!("    delete {member}_exists[{k}];"),
                            "}".to_owned(),
                        ] {
                            out.push(Commit::Line(l));
                        }
                    } else if layout.exists {
                        out.push(Commit::Line(format!("delete {member}_exists[{k}];")));
                    }
                    out.push(Commit::Line(format!("delete {member}{prefix}[{k}];")));
                }
                StorageOp::MapClear(_) => {}
                StorageOp::Entry(_, k, inner) => {
                    let k = self.operand(k);
                    if path.is_empty() {
                        mark_present(member, layout, &k, out);
                    }
                    let mut path = path.to_vec();
                    path.push(k);
                    self.map_ops(member, inner, &path, vt, out);
                }
                StorageOp::Let(b, v, inner) => {
                    let x = self.expr(v);
                    self.bind_let(b, &v.ty, x);
                    self.map_ops(member, inner, path, level, out);
                }
                StorageOp::If(c, t, f) => {
                    let c = self.operand(c);
                    let (then_lines, then_commits) = self.block(|p| {
                        let mut out = Vec::new();
                        p.map_ops(member, t, path, level, &mut out);
                        out
                    });
                    let other = f.as_ref().map(|f| {
                        self.block(|p| {
                            let mut out = Vec::new();
                            p.map_ops(member, f, path, level, &mut out);
                            out
                        })
                    });
                    let other_empty = other.as_ref().is_none_or(|(l, _)| l.is_empty());
                    if !then_lines.is_empty() || !other_empty {
                        self.emit(format!("if ({c}) {{"));
                        self.lines.extend(then_lines);
                        if let Some((lines, _)) = other.as_ref().filter(|(l, _)| !l.is_empty()) {
                            self.emit("} else {".to_owned());
                            self.lines.extend(lines.iter().cloned());
                        }
                        self.emit("}".to_owned());
                    }
                    out.push(Commit::If(c, then_commits, other.map(|(_, c)| c)));
                }
                StorageOp::Alias(..) => panic!("checked printer: map alias"),
            }
        }
    }

    fn commits(&mut self, cs: Vec<Commit>) {
        if !cs.is_empty() {
            if let Some(r) = self.route.as_mut() {
                r.written = true;
            }
        }
        for c in cs {
            match c {
                Commit::Line(l) => self.emit(l),
                Commit::If(c, t, f) => {
                    let f = f.filter(|f| !f.is_empty());
                    let (c, t, f) = match (t.is_empty(), f) {
                        (true, None) => continue,
                        (true, Some(f)) => (format!("!{c}"), f, None),
                        (false, f) => (c, t, f),
                    };
                    self.emit(format!("if ({}) {{", unparen(&c)));
                    self.depth += 1;
                    self.commits(t);
                    self.depth -= 1;
                    if let Some(f) = f {
                        self.emit("} else {".to_owned());
                        self.depth += 1;
                        self.commits(f);
                        self.depth -= 1;
                    }
                    self.emit("}".to_owned());
                }
            }
        }
    }

    fn sender_cond(&mut self, sender: &Sender) -> String {
        match sender {
            Sender::Member(m) => format!("(msg.sender == {m})"),
            Sender::Entity { entity, args } => format!("(msg.sender == {})", self.sender_address(entity, args)),
        }
    }

    /// The `from` alternatives joined by a lazy OR: an alternative's operands
    /// are evaluated only when every earlier alternative rejected the sender.
    fn sender_check(&mut self, guards: &[Guard]) -> Option<String> {
        let mut senders = guards.iter().filter_map(|g| match g {
            Guard::From { sender, .. } => Some(sender),
            Guard::Where { .. } => None,
        });
        let first = senders.next()?;
        let first = self.sender_cond(first);
        let rest: Vec<(Vec<(usize, String)>, String)> =
            senders.map(|s| self.block(|p| p.sender_cond(s))).collect();
        if rest.iter().all(|(lines, _)| lines.is_empty()) {
            let mut all = vec![first];
            all.extend(rest.into_iter().map(|(_, c)| c));
            return Some(all.join(" || "));
        }
        let ok = self.temp();
        self.emit(format!("bool {ok} = {first};"));
        for (lines, cond) in rest {
            self.emit(format!("if (!{ok}) {{"));
            self.lines.extend(lines);
            self.lines.push((self.depth + 1, format!("{ok} = {cond};")));
            self.emit("}".to_owned());
        }
        Some(ok)
    }

    fn guards(&mut self, guards: &[Guard]) {
        if let Some(check) = self.sender_check(guards) {
            let throws: Vec<Option<&ThrowTarget>> = guards
                .iter()
                .filter_map(|g| match g {
                    Guard::From { throw, .. } => Some(throw.as_ref()),
                    Guard::Where { .. } => None,
                })
                .collect();
            // Every sender failed; the first clause's error reports it when
            // all clauses name the same error (V60).
            let same = |a: &ThrowTarget, b: &ThrowTarget| match (a, b) {
                (ThrowTarget::Custom { name: x, .. }, ThrowTarget::Custom { name: y, .. }) => x == y,
                _ => a == b,
            };
            let throw = match throws.first() {
                Some(Some(t)) if throws.iter().all(|x| x.is_some_and(|x| same(x, t))) => Some(*t),
                _ => None,
            };
            self.require(check, throw);
        }
        for g in guards {
            if let Guard::Where { cond, throw } = g {
                let c = self.expr(cond).one();
                self.require(c, Some(throw));
            }
        }
    }

    /// The address `from Entity(identity)` admits: this contract for its own
    /// identity, otherwise the factory's CREATE2 prediction.
    fn sender_address(&mut self, entity: &str, args: &[TExpr]) -> String {
        let frame = self.route_frame();
        if *entity == frame.entity && own_identity(&frame.layout.identity, args) {
            return "address(this)".to_owned();
        }
        self.entity_address(entity, args)
    }

    fn entity_address(&mut self, entity: &str, args: &[TExpr]) -> String {
        let args: Vec<String> = self
            .operands(&args.iter().collect::<Vec<_>>())
            .into_iter()
            .map(V::one)
            .collect();
        gen_create2_address_expr(entity, &args)
    }

    /// `throw: None` is a sender check with no shared rejection code.
    fn require(&mut self, cond: String, throw: Option<&ThrowTarget>) {
        match throw {
            Some(ThrowTarget::Custom { name, args }) => {
                let (lines, args) = self.block(|p| p.args(args));
                if lines.is_empty() {
                    self.emit(format!("if (!({cond})) revert {name}({args});"));
                } else {
                    self.emit(format!("if (!({cond})) {{"));
                    self.lines.extend(lines);
                    self.lines.push((self.depth + 1, format!("revert {name}({args});")));
                    self.emit("}".to_owned());
                }
            }
            Some(ThrowTarget::Code(n)) => self.emit(format!("require({cond}, \"throw({n})\");")),
            None => self.emit(format!("require({cond}, \"from clause failed\");")),
        }
    }

    fn args(&mut self, args: &[TExpr]) -> String {
        self.operands(&args.iter().collect::<Vec<_>>())
            .into_iter()
            .map(V::one)
            .collect::<Vec<_>>()
            .join(", ")
    }

    fn actions(&mut self, actions: &[Action]) {
        for a in actions {
            match a {
                Action::Let(b, e) => {
                    if !self.destructure_let(b, e) {
                        let v = self.expr(e);
                        self.bind_let(b, &e.ty, v);
                    }
                }
                Action::LetSome(b, e) => {
                    let Ty::Option(payload) = &e.ty else {
                        unreachable!("`let some` checks an `Option`")
                    };
                    let v = self.expr(e).one();
                    let v = if self.is_name(&v) { v } else { self.local(&e.ty, v) };
                    let name = self.option_name(payload);
                    self.emit(format!("require({}, \"let some on None\");", option_tag_some_cond(&v, &name)));
                    self.bind(b, payload, V::One(format!("{v}.some_0")), true);
                }
                Action::LetNone(e) => {
                    let Ty::Option(payload) = &e.ty else {
                        unreachable!("`let none` checks an `Option`")
                    };
                    let v = self.expr(e).one();
                    let v = if self.is_name(&v) { v } else { self.local(&e.ty, v) };
                    let name = self.option_name(payload);
                    self.emit(format!("require(!({}), \"let none on Some\");", option_tag_some_cond(&v, &name)));
                }
                Action::Note(text) => self.emit(format!("// {text}")),
                Action::PlatformEffect(call) => self.emit(format!("// EVM: {call} — no-op on EVM")),
                Action::Upgrade { kind, target, operand } => {
                    let target = self.expr(target).one();
                    let operand = self.expr(operand).one();
                    let helper = match kind {
                        crate::ir::checked::UpgradeKind::To => "_cam_upgradeTo",
                        crate::ir::checked::UpgradeKind::ToAndCall => "_cam_upgradeToAndCall",
                    };
                    self.emit(format!("{helper}({}, {});", unparen(&target), unparen(&operand)));
                }
                Action::If(c, t, f) => {
                    let c = self.expr(c).one();
                    let (then, ()) = self.block(|p| p.actions(t));
                    self.emit(format!("if ({}) {{", unparen(&c)));
                    self.lines.extend(then);
                    if f.is_empty() {
                        self.emit("}".to_owned());
                    } else {
                        let (other, ()) = self.block(|p| p.actions(f));
                        self.emit("} else {".to_owned());
                        self.lines.extend(other);
                        self.emit("}".to_owned());
                    }
                }
                Action::Return(vs) => {
                    let vs: Vec<String> = self
                        .operands(&vs.iter().collect::<Vec<_>>())
                        .into_iter()
                        .flat_map(|v| match v {
                            V::One(x) => vec![x],
                            V::Many(xs) => xs.into_iter().map(V::one).collect(),
                        })
                        .collect();
                    match vs.as_slice() {
                        [] => self.emit("return;".to_owned()),
                        [v] => self.emit(format!("return {v};")),
                        vs => self.emit(format!("return ({});", vs.join(", "))),
                    }
                }
                Action::Throw(ThrowTarget::Code(n)) => {
                    self.emit(format!("revert(\"throw({n})\");"))
                }
                Action::Throw(ThrowTarget::Custom { name, args }) => {
                    let args = self.args(args);
                    self.emit(format!("revert {name}({args});"));
                }
                Action::Emit { event, args } => {
                    let args = self.args(args);
                    self.emit(format!("emit {event}({args});"));
                }
                Action::Send {
                    message: None,
                    dest,
                    value,
                    data,
                    ..
                } => {
                    let d = self.destination(dest);
                    let options: Vec<&TExpr> = value.iter().chain(data).collect();
                    let mut vs = self.operands(&options).into_iter().map(V::one);
                    let v = value.as_ref().map_or("0".to_owned(), |_| vs.next().unwrap());
                    let data = data.as_ref().map_or("bytes(\"\")".to_owned(), |_| vs.next().unwrap());
                    self.emit(format!(
                        "{{ (bool ok, ) = payable({d}).call{{value: {v}}}({data}); \
                         if (!ok) revert(\"transfer failed\"); }}"
                    ));
                }
                Action::Send {
                    message: Some((name, MessageTarget::Untyped)),
                    args,
                    dest,
                    value,
                    ..
                } => self.untyped_message(name, args, dest, value.as_ref()),
                Action::Send {
                    message: Some((name, target)),
                    args,
                    dest,
                    value,
                    on_revert: Some(on),
                    ..
                } => {
                    self.remapped_message(name, target, args, dest, value.as_ref(), None, on);
                }
                Action::Send {
                    message: Some((name, target)),
                    args,
                    dest,
                    value,
                    ..
                } => {
                    let call = self.message_call(name, target, args, dest, value.as_ref());
                    self.emit(format!("{call};"));
                }
                Action::Capture {
                    binding,
                    message,
                    target,
                    args,
                    dest,
                    value,
                    on_revert: Some(on),
                } => {
                    let ty = self.bindings[binding.0 as usize].ty.clone();
                    let v = self
                        .remapped_message(message, target, args, dest, value.as_ref(), Some(&ty), on)
                        .expect("a capture has a reply");
                    self.bind(&Binder::Bind(*binding), &ty, V::One(v), true);
                }
                Action::Capture {
                    binding,
                    message,
                    target,
                    args,
                    dest,
                    value,
                    on_revert: None,
                } => {
                    let call = self.message_call(message, target, args, dest, value.as_ref());
                    let ty = self.bindings[binding.0 as usize].ty.clone();
                    // A multi-value result lands in one local per element.
                    let v = self.destructure(call, &ty);
                    self.bind(&Binder::Bind(*binding), &ty, v, true);
                }
                Action::For(b, it, body) => self.for_loop(a as *const Action as usize, b, it, body),
                Action::CallRoute { name, args } => {
                    let args = self.args(args);
                    let private = self.route_frame().layout.private.contains(name);
                    let prefix = if private { "_" } else { "" };
                    self.emit(format!("{prefix}{}({args});", sol_sanitize_ident(name)));
                }
                Action::Deploy { entity, args, value } => {
                    let all: Vec<&TExpr> = args.iter().chain(value).collect();
                    let mut vs: Vec<String> = self.operands(&all).into_iter().map(V::one).collect();
                    let value = value.as_ref().map(|_| vs.pop().unwrap());
                    let options = value.map_or(String::new(), |v| format!("{{value: {v}}}"));
                    self.emit(format!(
                        "ICambrianFactory(_factory).deploy{entity}{options}({});",
                        vs.join(", ")
                    ));
                }
            }
        }
    }

    /// The bound is evaluated once, before the first iteration.
    /// The pass of a [`LoopSnap`] over its loop's iterations, before the
    /// commit: one memory array per read.
    fn loop_pass(&mut self, l: &LoopSnap) -> LoopPrinted {
        let mut out = LoopPrinted::default();
        let j = self.temp();
        let (n, bind): (String, Box<dyn Fn(&mut Self)>) = match l.it {
            Iter::Range(lo, hi) => {
                let mut vs = self.operands(&[lo, hi]).into_iter().map(V::one);
                let (start, end) = (vs.next().unwrap(), vs.next().unwrap());
                let n = self.local(&Ty::U256, format!("{end} > {start} ? uint256({end}) - uint256({start}) : 0"));
                let ty = lo.ty.clone();
                let (b, start, j2) = (l.binder.clone(), start, j.clone());
                (n, Box::new(move |p: &mut Self| {
                    let sol = p.base(&ty);
                    p.bind(&b, &ty, V::One(format!("{sol}(uint256({start}) + {j2})")), true)
                }))
            }
            Iter::Vec(xs) => {
                let Ty::Vec(elem) = &xs.ty else { unreachable!("the checker iterates only a `Vec`") };
                let ty = xs.ty.clone();
                let v = self.expr(xs).one();
                let xs = self.local(&ty, v);
                let n = self.local(&Ty::U256, format!("{xs}.length"));
                let (b, elem, j2) = (l.binder.clone(), (**elem).clone(), j.clone());
                (n, Box::new(move |p: &mut Self| p.bind(&b, &elem, V::One(format!("{xs}[{j2}]")), true)))
            }
            Iter::Keys(m) | Iter::Values(m) | Iter::Entries(m) => {
                let Ty::Map(k, v) = &m.ty else { unreachable!("the checker iterates the keys of a map only") };
                let keys = self.key_array(m);
                let ks = self.local(&Ty::Vec(k.clone()), keys);
                let n = self.local(&Ty::U256, format!("{ks}.length"));
                let vs = (!matches!(l.it, Iter::Keys(_))).then(|| {
                    let map = self.expr(m).one();
                    let vs = self.temp();
                    let i = self.temp();
                    let d = self.decl(&Ty::Vec(v.clone()));
                    let base = self.base(&Ty::Vec(v.clone()));
                    self.emit(format!("{d} {vs} = new {base}({n});"));
                    self.emit(format!("for (uint256 {i} = 0; {i} < {n}; ++{i}) {{"));
                    self.emit(format!("    {vs}[{i}] = {map}[{ks}[{i}]];"));
                    self.emit("}".to_owned());
                    vs
                });
                if l.iter {
                    out.keys = Some(ks.clone());
                    out.values = vs.clone();
                }
                let (b, k, v, j2, kind) = (l.binder.clone(), (**k).clone(), (**v).clone(), j.clone(), l.it.clone());
                (n, Box::new(move |p: &mut Self| match (&kind, &vs) {
                    (Iter::Keys(_), _) => p.bind(&b, &k, V::One(format!("{ks}[{j2}]")), true),
                    (Iter::Values(_), Some(vs)) => p.bind(&b, &v, V::One(format!("{vs}[{j2}]")), true),
                    (_, Some(vs)) => {
                        let ty = Ty::Tuple(vec![k.clone(), v.clone()]);
                        let item = V::Many(vec![V::One(format!("{ks}[{j2}]")), V::One(format!("{vs}[{j2}]"))]);
                        p.bind(&b, &ty, item, true)
                    }
                    _ => unreachable!(),
                }))
            }
        };
        if l.reads.is_empty() {
            return out;
        }
        let arrays: Vec<String> = l
            .reads
            .iter()
            .map(|e| {
                let a = self.temp();
                let d = self.decl(&Ty::Vec(Box::new(e.ty.clone())));
                let base = self.base(&Ty::Vec(Box::new(e.ty.clone())));
                self.emit(format!("{d} {a} = new {base}({n});"));
                a
            })
            .collect();
        let (lines, ()) = self.block(|p| {
            bind(p);
            for (e, a) in l.reads.iter().zip(&arrays) {
                let v = p.expr(e).one();
                p.emit(format!("{a}[{j}] = {v};"));
            }
        });
        self.emit(format!("for (uint256 {j} = 0; {j} < {n}; ++{j}) {{"));
        self.lines.extend(lines);
        self.emit("}".to_owned());
        out.reads = l.reads.iter().map(|e| e.id).zip(arrays).collect();
        out
    }

    /// Points the loop's snapshot reads at position `index`.
    fn loop_reads(&mut self, at: usize, index: &str) {
        let reads = match self.route.as_ref().and_then(|r| r.loops.get(&at)) {
            Some(l) => l.reads.clone(),
            None => return,
        };
        for (id, a) in reads {
            self.subst.insert(id, format!("{a}[{index}]"));
        }
    }

    fn for_loop(&mut self, at: usize, b: &Binder, it: &Iter, body: &[Action]) {
        match it {
            Iter::Range(lo, hi) => {
                let mut vs = self.operands(&[lo, hi]).into_iter().map(V::one);
                let (start, end) = (vs.next().unwrap(), vs.next().unwrap());
                let end = if matches!(hi.kind, TExprKind::Local(_) | TExprKind::Int { .. }) {
                    end
                } else {
                    self.local(&hi.ty, end)
                };
                let d = self.decl(&lo.ty);
                let (lines, i) = self.block(|p| {
                    let i = match b {
                        Binder::Bind(id) => {
                            let i = p.fresh(&p.bindings[id.0 as usize].name.clone());
                            p.values[id.0 as usize] = Some(V::One(i.clone()));
                            i
                        }
                        _ => p.temp(),
                    };
                    p.loop_reads(at, &format!("(uint256({i}) - uint256({start}))"));
                    p.actions(body);
                    i
                });
                self.emit(format!("for ({d} {i} = {start}; {i} < {end}; ++{i}) {{"));
                self.lines.extend(lines);
                self.emit("}".to_owned());
            }
            Iter::Vec(xs) => {
                let Ty::Vec(elem) = &xs.ty else {
                    unreachable!("the checker iterates only a `Vec`")
                };
                let local = matches!(xs.kind, TExprKind::Local(_));
                let ty = xs.ty.clone();
                let mut xs = self.expr(xs).one();
                if !local {
                    xs = self.local(&ty, xs);
                }
                let n = self.local(&Ty::U256, format!("{xs}.length"));
                let i = self.temp();
                let (lines, ()) = self.block(|p| {
                    if let Binder::Bind(_) = b {
                        p.bind(b, elem, V::One(format!("{xs}[{i}]")), true);
                    }
                    p.loop_reads(at, &i);
                    p.actions(body);
                });
                self.emit(format!("for (uint256 {i} = 0; {i} < {n}; ++{i}) {{"));
                self.lines.extend(lines);
                self.emit("}".to_owned());
            }
            Iter::Keys(m) | Iter::Values(m) | Iter::Entries(m) => {
                let Ty::Map(k, v) = &m.ty else {
                    unreachable!("the checker iterates the keys of a map only")
                };
                let snap = self.route.as_ref().and_then(|r| r.loops.get(&at)).and_then(|l| l.keys.clone().map(|k| (k, l.values.clone())));
                let (ks, snap_vs) = match snap {
                    Some((ks, vs)) => (ks, Some(vs)),
                    None => {
                        let keys = self.key_array(m);
                        (self.local(&Ty::Vec(k.clone()), keys), None)
                    }
                };
                let n = self.local(&Ty::U256, format!("{ks}.length"));
                let vs = if let Some(vs) = snap_vs {
                    vs
                } else if matches!(it, Iter::Keys(_)) {
                    None
                } else {
                    let map = self.expr(m).one();
                    let vs = self.temp();
                    let j = self.temp();
                    let d = self.decl(&Ty::Vec(v.clone()));
                    let base = self.base(&Ty::Vec(v.clone()));
                    self.emit(format!("{d} {vs} = new {base}({n});"));
                    self.emit(format!("for (uint256 {j} = 0; {j} < {n}; ++{j}) {{"));
                    self.emit(format!("    {vs}[{j}] = {map}[{ks}[{j}]];"));
                    self.emit("}".to_owned());
                    Some(vs)
                };
                let i = self.temp();
                let (lines, ()) = self.block(|p| {
                    match (it, &vs) {
                        (Iter::Keys(_), _) => p.bind(b, k, V::One(format!("{ks}[{i}]")), true),
                        (Iter::Values(_), Some(vs)) => p.bind(b, v, V::One(format!("{vs}[{i}]")), true),
                        (_, Some(vs)) => {
                            let ty = Ty::Tuple(vec![(**k).clone(), (**v).clone()]);
                            let item = V::Many(vec![V::One(format!("{ks}[{i}]")), V::One(format!("{vs}[{i}]"))]);
                            p.bind(b, &ty, item, true)
                        }
                        _ => unreachable!(),
                    }
                    p.loop_reads(at, &i);
                    p.actions(body);
                });
                self.emit(format!("for (uint256 {i} = 0; {i} < {n}; ++{i}) {{"));
                self.lines.extend(lines);
                self.emit("}".to_owned());
            }
        }
    }

    /// The iterated operands, read once into names before the loop.
    fn prepare(&mut self, it: &Iter) -> Loop {
        match it {
            Iter::Range(lo, hi) => {
                let mut vs = self.operands(&[lo, hi]).into_iter().map(V::one);
                let (start, end) = (vs.next().unwrap(), vs.next().unwrap());
                let stable = |e: &TExpr| matches!(e.kind, TExprKind::Local(_) | TExprKind::Int { .. });
                let start = if stable(lo) { start } else { self.local(&lo.ty, start) };
                let end = if stable(hi) { end } else { self.local(&hi.ty, end) };
                Loop::Range { start, end, ty: lo.ty.clone() }
            }
            Iter::Vec(xs) => {
                let Ty::Vec(elem) = &xs.ty else {
                    unreachable!("the checker iterates only a `Vec`")
                };
                let v = self.expr(xs).one();
                let v = if self.is_name(&v) { v } else { self.local(&xs.ty, v) };
                let n = self.local(&Ty::U256, format!("{v}.length"));
                Loop::Vec { xs: v, n, elem: (**elem).clone(), map: None }
            }
            Iter::Keys(m) | Iter::Values(m) | Iter::Entries(m) => {
                let Ty::Map(k, v) = &m.ty else {
                    unreachable!("the checker iterates the keys of a map only")
                };
                let keys = self.key_array(m);
                let n = self.local(&Ty::U256, format!("{keys}.length"));
                match it {
                    Iter::Keys(_) => Loop::Vec { xs: keys, n, elem: (**k).clone(), map: None },
                    Iter::Values(_) => {
                        Loop::Vec { xs: keys, n, elem: (**v).clone(), map: Some(self.expr(m).one()) }
                    }
                    _ => Loop::Entries {
                        keys,
                        n,
                        elem: Ty::Tuple(vec![(**k).clone(), (**v).clone()]),
                        map: self.expr(m).one(),
                    },
                }
            }
        }
    }

    /// Emits the loop; `body` runs in its block with the current element,
    /// already bound to `first`. An element nothing reads is not declared.
    fn each(&mut self, l: &Loop, first: &Binder, used: bool, head: &[String], body: impl FnOnce(&mut Self, V)) {
        match l {
            Loop::Range { start, end, ty } => {
                let d = self.decl(ty);
                let (lines, i) = self.block(|p| {
                    let i = match first {
                        Binder::Bind(id) => p.fresh(&p.bindings[id.0 as usize].name.clone()),
                        _ => p.temp(),
                    };
                    for line in head {
                        p.emit(line.clone());
                    }
                    let item = p.bind_item(first, ty, V::One(i.clone()));
                    body(p, item);
                    i
                });
                self.emit(format!("for ({d} {i} = {start}; {i} < {end}; ++{i}) {{"));
                self.lines.extend(lines);
            }
            Loop::Vec { xs, n, elem, map } => {
                let i = self.temp();
                let read = match map {
                    Some(m) => format!("{m}[{xs}[{i}]]"),
                    None => format!("{xs}[{i}]"),
                };
                let (lines, ()) = self.block(|p| {
                    for line in head {
                        p.emit(line.clone());
                    }
                    let item = if used {
                        p.bind_item(first, elem, V::One(read))
                    } else {
                        V::One(read)
                    };
                    body(p, item);
                });
                self.emit(format!("for (uint256 {i} = 0; {i} < {n}; ++{i}) {{"));
                self.lines.extend(lines);
            }
            Loop::Entries { keys, n, elem, map } => {
                let i = self.temp();
                let (lines, ()) = self.block(|p| {
                    for line in head {
                        p.emit(line.clone());
                    }
                    let Ty::Tuple(ts) = elem else {
                        unreachable!("an entry is a key and a value")
                    };
                    let key = p.local(&ts[0], format!("{keys}[{i}]"));
                    let read = V::Many(vec![V::One(key.clone()), V::One(format!("{map}[{key}]"))]);
                    let item = if used { p.bind_item(first, elem, read) } else { read };
                    body(p, item);
                });
                self.emit(format!("for (uint256 {i} = 0; {i} < {n}; ++{i}) {{"));
                self.lines.extend(lines);
            }
        }
        self.emit("}".to_owned());
    }

    /// Binds an element; a name is shared rather than copied.
    fn bind_item(&mut self, b: &Binder, ty: &Ty, v: V) -> V {
        match (b, &v) {
            (Binder::Bind(id), V::One(x)) if self.is_name(x) => {
                self.values[id.0 as usize] = Some(v.clone());
                v
            }
            (Binder::Bind(id), _) => {
                self.bind(b, ty, v, true);
                self.values[id.0 as usize].clone().expect("bound element")
            }
            _ => {
                self.bind(b, ty, v.clone(), true);
                v
            }
        }
    }

    /// The `take` limits of a chain, each evaluated once, in order.
    fn take_limits(&mut self, stages: &[Stage]) -> Vec<String> {
        stages
            .iter()
            .filter_map(|s| match s {
                Stage::Take(n) => Some(n),
                _ => None,
            })
            .map(|n| {
                let v = self.expr(n).one();
                if self.is_name(&v) || matches!(n.kind, TExprKind::Int { .. }) {
                    v
                } else {
                    self.local(&n.ty, v)
                }
            })
            .collect()
    }

    /// One loop over `l` running `stages`; `term` receives the element that
    /// passes them all, after `item` is bound to it.
    fn chain(&mut self, l: &Loop, stages: &[Stage], limits: Vec<String>, item: &Binder, reads: &[&TExpr], term: impl FnOnce(&mut Self)) {
        let takes: Vec<(String, String)> = limits
            .into_iter()
            .map(|n| (n, self.local(&Ty::U256, "0".to_owned())))
            .collect();
        let positions: Vec<String> = stages
            .iter()
            .filter(|s| matches!(s, Stage::Enumerate))
            .map(|_| self.local(&Ty::U256, "0".to_owned()))
            .collect();
        // The loop binds the element to the first binder unless an `enumerate` comes before it.
        let wildcard = Binder::Wildcard;
        let (first, staged, chained) = match stages.iter().find(|s| !matches!(s, Stage::Take(_))) {
            Some(Stage::Filter(b, _) | Stage::Map(b, _)) => (b, true, true),
            Some(_) => (&wildcard, false, true),
            None => (item, false, false),
        };
        let mut all: Vec<&TExpr> = stages
            .iter()
            .filter_map(|s| match s {
                Stage::Filter(_, e) | Stage::Map(_, e) => Some(e),
                Stage::Take(_) | Stage::Enumerate => None,
            })
            .collect();
        all.extend_from_slice(reads);
        let used = binds_used(first, &all);
        let elem = l.elem().clone();
        let head: Vec<String> = takes.iter().map(|(n, t)| format!("if ({t} >= {n}) break;")).collect();
        self.each(l, first, used, &head, |p, mut cur| {
            let mut takes = takes.iter();
            let mut positions = positions.iter();
            let mut elem = elem;
            let mut pending = staged;
            for stage in stages {
                match stage {
                    Stage::Take(_) => {
                        let (_, t) = takes.next().expect("one counter per `take`");
                        p.emit(format!("++{t};"));
                    }
                    Stage::Enumerate => {
                        let at = positions.next().expect("one counter per `enumerate`");
                        let i = p.local(&Ty::U256, format!("{at}++"));
                        cur = V::Many(vec![V::One(i), cur]);
                        elem = Ty::Tuple(vec![Ty::Scalar(Scalar::Usize), elem.clone()]);
                    }
                    Stage::Filter(b, c) => {
                        if !std::mem::take(&mut pending) {
                            cur = p.bind_item(b, &elem, cur);
                        }
                        let c = p.expr(c).one();
                        p.emit(format!("if (!({c})) continue;"));
                    }
                    Stage::Map(b, m) => {
                        if !std::mem::take(&mut pending) {
                            cur = p.bind_item(b, &elem, cur);
                        }
                        let v = p.expr(m);
                        cur = p.spill(v, &m.ty);
                        elem = m.ty.clone();
                    }
                }
            }
            if chained {
                p.bind_item(item, &elem, cur);
            }
            term(p);
        });
    }

    /// `iter.filter(..).map(..).fold(init, |acc, x| body)`: the accumulator
    /// is a local the body reassigns once per kept element.
    fn fold(&mut self, ty: &Ty, f: &Fold) -> V {
        let l = self.prepare(&f.iter);
        let limits = self.take_limits(&f.stages);
        let init = self.expr(&f.init);
        let hint = match &f.acc {
            Binder::Bind(id) => self.bindings[id.0 as usize].name.clone(),
            _ => "acc".to_owned(),
        };
        let slot = self.declare(&hint, ty, init);
        self.alias(&f.acc, &slot);
        let target = slot.clone();
        self.chain(&l, &f.stages, limits, &f.item, &[&f.body], |p| {
            let v = p.expr(&f.body);
            let v = match v {
                V::Many(_) => p.copy(v, ty),
                v => v,
            };
            let depth = p.depth;
            p.assign(&target, v, depth);
        });
        slot
    }

    /// `for x in iter => body` or `iter.<stages>.collect()` as a value: a
    /// fresh array, one entry per element that passes.
    fn collect(&mut self, ty: &Ty, c: &Collect) -> String {
        let l = self.prepare(&c.iter);
        let Ty::Vec(out_elem) = ty else {
            unreachable!("a collect yields a `Vec`")
        };
        let limits = self.take_limits(&c.stages);
        let n = match &l {
            Loop::Vec { n, .. } | Loop::Entries { n, .. } => n.clone(),
            Loop::Range { start, end, ty } => {
                let width = match ty.integer(Domain::Evm) {
                    Some((_, true)) => format!("uint256(int256({end}) - int256({start}))"),
                    _ => format!("uint256({end} - {start})"),
                };
                self.local(&Ty::U256, format!("{start} < {end} ? {width} : 0"))
            }
        };
        let out = self.local(ty, format!("new {}[]({n})", self.base(out_elem)));
        let k = self.local(&Ty::U256, "0".to_owned());
        let (o, kk) = (out.clone(), k.clone());
        self.chain(&l, &c.stages, limits, &c.item, &[&c.body], |p| {
            let v = p.expr(&c.body).one();
            p.emit(format!("{o}[{kk}++] = {v};"));
        });
        if c.stages.iter().any(|s| matches!(s, Stage::Filter(..) | Stage::Take(_))) {
            // Shrinks the array this code just allocated: memory-safe.
            self.emit(format!("assembly (\"memory-safe\") {{ mstore({out}, {k}) }}"));
        }
        out
    }

    /// Points a binder at existing locals.
    fn alias(&mut self, b: &Binder, v: &V) {
        match (b, v) {
            (Binder::Bind(id), v) => self.values[id.0 as usize] = Some(v.clone()),
            (Binder::Tuple(bs), V::Many(vs)) if bs.len() == vs.len() => {
                for (b, v) in bs.iter().zip(vs) {
                    self.alias(b, v);
                }
            }
            (Binder::Wildcard, _) => {}
            _ => panic!("checked printer: accumulator shape mismatch"),
        }
    }

    /// Copies every leaf into a fresh local, so a reassignment reads only old values.
    fn copy(&mut self, v: V, ty: &Ty) -> V {
        match (v, ty) {
            (V::Many(vs), Ty::Tuple(ts)) if vs.len() == ts.len() => {
                V::Many(vs.into_iter().zip(ts).map(|(v, t)| self.copy(v, t)).collect())
            }
            (V::One(x), ty) => V::One(self.local(ty, x)),
            _ => panic!("checked printer: tuple shape mismatch in an accumulator"),
        }
    }

    /// Evaluates a send destination once, into a name the zero check and the
    /// call share.
    fn destination(&mut self, dest: &TExpr) -> String {
        let d = self.expr(dest).one();
        let read = matches!(dest.kind, TExprKind::Msg(_) | TExprKind::Sys(_));
        let d = if self.is_name(&d) || read {
            d
        } else {
            self.local(&Ty::Scalar(Scalar::Address), d)
        };
        self.emit(format!(
            "require({d} != address(0), \"Cambrian EVM: zero send destination\");"
        ));
        d
    }

    /// Message arguments, then the `value` option, as call operands.
    fn message_operands(&mut self, args: &[TExpr], value: Option<&TExpr>) -> (String, Option<String>) {
        let mut xs: Vec<&TExpr> = args.iter().collect();
        xs.extend(value);
        let mut vs: Vec<String> = self.operands(&xs).into_iter().map(V::one).collect();
        let v = value.map(|_| vs.pop().expect("value operand"));
        (vs.join(", "), v)
    }

    /// A typed message call: an internal call when this contract sends to
    /// itself, otherwise an interface call on the destination.
    fn message_call(
        &mut self,
        name: &str,
        target: &MessageTarget,
        args: &[TExpr],
        dest: &TExpr,
        value: Option<&TExpr>,
    ) -> String {
        let frame = self.route_frame();
        let own = matches!(target, MessageTarget::Entity(e) if *e == frame.entity)
            && matches!(&dest.kind, TExprKind::EntityAddress { entity, args }
                if *entity == frame.entity && own_identity(&frame.layout.identity, args));
        let private = own && frame.layout.private.contains(name);
        // A private route is reachable only from its own instance: a send to
        // another instance of this entity reverts unless it is this one.
        // The message's target type names the entity, whatever the destination
        // expression is (`E.address(k)` or a value typed `Address<E>`).
        let same_entity = matches!(target, MessageTarget::Entity(e) if *e == frame.entity);
        if same_entity && !own && frame.layout.private.contains(name) {
            let d = self.destination(dest);
            self.emit(format!("require({d} == address(this), \"cam:self-only\");"));
            let (args, v) = self.message_operands(args, value);
            let v = v.filter(|v| v != "0").unwrap_or_else(|| "0".to_owned());
            let args = if args.is_empty() { v } else { format!("{v}, {args}") };
            return format!("{}({args})", cam_self_caller_name(name));
        }
        let entry = sol_sanitize_ident(name);
        let d = (!own).then(|| self.destination(dest));
        let (args, v) = self.message_operands(args, value);
        let v = v.filter(|v| v != "0");
        if private {
            let v = v.unwrap_or_else(|| "0".to_owned());
            let args = if args.is_empty() { v } else { format!("{v}, {args}") };
            return format!("{}({args})", cam_self_caller_name(name));
        }
        let receiver = match (d, target) {
            (None, _) => "this".to_owned(),
            (Some(d), MessageTarget::Entity(e) | MessageTarget::Extern(e)) => {
                format!("{}({d})", self.ctx.interface_cast_name(e))
            }
            (Some(_), MessageTarget::Untyped) => unreachable!("untyped messages are calls by signature"),
        };
        match v {
            Some(v) => format!("{receiver}.{entry}{{value: {v}}}({args})"),
            None => format!("{receiver}.{entry}({args})"),
        }
    }

    /// A typed message with `on revert throw …` (plan `typed-call-failure-remap`):
    /// a low-level call, so that every failure of the call itself — a revert,
    /// failed funding, a target without code, a reply that does not decode as
    /// `reply` — aborts with `on` instead of the callee's error. The receiver
    /// and arguments are evaluated before the call as for an ordinary message
    /// (the zero-destination guard stays the caller's own), and `on`'s
    /// arguments only on the failure path. Returns the decoded reply.
    fn remapped_message(
        &mut self,
        name: &str,
        target: &MessageTarget,
        args: &[TExpr],
        dest: &TExpr,
        value: Option<&TExpr>,
        reply: Option<&Ty>,
        on: &ThrowTarget,
    ) -> Option<String> {
        let frame = self.route_frame();
        let own = matches!(target, MessageTarget::Entity(e) if *e == frame.entity)
            && matches!(&dest.kind, TExprKind::EntityAddress { entity, args }
                if *entity == frame.entity && own_identity(&frame.layout.identity, args));
        let same_entity = matches!(target, MessageTarget::Entity(e) if *e == frame.entity);
        assert!(
            !(same_entity && frame.layout.private.contains(name)),
            "`on revert` on a private route is refused by E34 (an internal call has no revert to remap)"
        );
        let iface = match target {
            MessageTarget::Entity(e) | MessageTarget::Extern(e) => self.ctx.interface_cast_name(e),
            MessageTarget::Untyped => unreachable!("E34 refuses `on revert` on an untyped message"),
        };
        let addr = if own { "address(this)".to_owned() } else { self.destination(dest) };
        let (vals, v) = self.message_operands(args, value);
        let v = v.filter(|v| v != "0");
        let entry = sol_sanitize_ident(name);
        let ok = self.temp();
        let ret = self.temp();
        let call = match v {
            Some(v) => format!("payable({addr}).call{{value: {v}}}"),
            None => format!("{addr}.call"),
        };
        self.emit(format!(
            "(bool {ok}, bytes memory {ret}) = {call}(abi.encodeCall({iface}.{entry}, ({vals})));"
        ));
        let word = format!("abi.decode({ret}, (uint256))");
        let mut failed = format!("!{ok} || {addr}.code.length == 0");
        if let Some(ty) = reply {
            failed.push_str(&format!(" || {ret}.length < 32"));
            if let Some(fits) = reply_word_fits(ty, &word) {
                failed.push_str(&format!(" || !({fits})"));
            }
        }
        let (throw, ()) = self.block(|p| p.actions(std::slice::from_ref(&Action::Throw(on.clone()))));
        self.emit(format!("if ({failed}) {{"));
        self.lines.extend(throw);
        self.emit("}".to_owned());
        reply.map(|ty| reply_from_word(ty, &word, &self.base(ty)))
    }

    /// A message whose receiver type is unknown: a low-level call by signature.
    fn untyped_message(&mut self, name: &str, args: &[TExpr], dest: &TExpr, value: Option<&TExpr>) {
        let d = self.destination(dest);
        let sig: Vec<String> = args.iter().map(|a| self.base(&a.ty)).collect();
        let (vals, v) = self.message_operands(args, value);
        let v = v.unwrap_or_else(|| "0".to_owned());
        let payload = if vals.is_empty() {
            format!("abi.encodeWithSignature(\"{name}({})\")", sig.join(","))
        } else {
            format!("abi.encodeWithSignature(\"{name}({})\", {vals})", sig.join(","))
        };
        self.emit(format!(
            "{{ (bool ok, ) = payable({d}).call{{value: {v}}}({payload}); \
             if (!ok) revert(\"named send {} failed\"); }}",
            sol_sanitize_ident(name)
        ));
    }

    /// Runs `f` as the body of a nested block and returns its statements.
    fn block<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> (Vec<(usize, String)>, T) {
        let outer = std::mem::take(&mut self.lines);
        self.depth += 1;
        self.scopes.push(Vec::new());
        let value = f(self);
        self.scopes.pop();
        self.depth -= 1;
        (std::mem::replace(&mut self.lines, outer), value)
    }

    /// Declares the leaves of a value of type `ty` under `name`.
    fn declare(&mut self, name: &str, ty: &Ty, v: V) -> V {
        match (ty, v) {
            (Ty::Tuple(ts), V::Many(vs)) if ts.len() == vs.len() => V::Many(
                ts.iter()
                    .zip(vs)
                    .enumerate()
                    .map(|(i, (t, v))| self.declare(&format!("{name}_{i}"), t, v))
                    .collect(),
            ),
            (Ty::Tuple(_), _) => panic!("checked printer: tuple shape mismatch for `{name}`"),
            (_, v) => {
                let v = v.one();
                let n = self.fresh(name);
                let d = self.decl(ty);
                self.emit(format!("{d} {n} = {v};"));
                V::One(n)
            }
        }
    }

    /// A `let`: a discarded value still evaluates, so a failure in it (a
    /// division by zero, a narrowing) still reverts.
    fn bind_let(&mut self, b: &Binder, ty: &Ty, v: V) {
        match b {
            Binder::Wildcard => self.discard(ty, v),
            b => self.bind(b, ty, v, true),
        }
    }

    fn leaves_named(&self, v: &V) -> bool {
        match v {
            V::One(x) => self.is_name(x),
            V::Many(vs) => vs.iter().all(|v| self.leaves_named(v)),
        }
    }

    /// `v` evaluated into locals now.
    fn settle_v(&mut self, ty: &Ty, v: V) -> V {
        match (ty, v) {
            (Ty::Tuple(ts), V::Many(vs)) if ts.len() == vs.len() => {
                V::Many(ts.iter().zip(vs).map(|(t, v)| self.settle_v(t, v)).collect())
            }
            (ty, V::One(x)) if !self.is_name(&x) => {
                let t = self.temp();
                let d = self.decl(ty);
                self.emit(format!("{d} {t} = {x};"));
                V::One(t)
            }
            (_, v) => v,
        }
    }

    fn discard(&mut self, ty: &Ty, v: V) {
        match (ty, v) {
            (Ty::Tuple(ts), V::Many(vs)) if ts.len() == vs.len() => {
                for (t, v) in ts.iter().zip(vs) {
                    self.discard(t, v);
                }
            }
            (ty, V::One(x)) if !self.is_name(&x) => {
                let t = self.temp();
                let d = self.decl(ty);
                self.emit(format!("{d} {t} = {x};"));
            }
            _ => {}
        }
    }

    fn bind(&mut self, b: &Binder, ty: &Ty, v: V, top: bool) {
        match (b, v) {
            (Binder::Bind(id), v) if self.predeclared.contains(id) => match (self.values[id.0 as usize].clone().unwrap(), v) {
                (V::Many(names), V::Many(vs)) => {
                    for (n, v) in names.into_iter().zip(vs) {
                        self.emit(format!("{} = {};", n.one(), v.one()));
                    }
                }
                (name, v) => {
                    let name = name.one();
                    self.emit(format!("{name} = {};", v.one()));
                }
            },
            (Binder::Bind(id), v) => {
                let binding = &self.bindings[id.0 as usize];
                let (name, ty) = (binding.name.clone(), binding.ty.clone());
                let out = self.declare(&name, &ty, v);
                self.values[id.0 as usize] = Some(out);
            }
            (Binder::Wildcard, _) if top => {}
            // A tuple component still evaluates, as in `main`'s destructure.
            (Binder::Wildcard, V::One(x)) if !self.is_name(&x) => {
                let t = self.temp();
                let d = self.decl(ty);
                self.emit(format!("{d} {t} = {x};"));
            }
            (Binder::Wildcard, _) => {}
            (Binder::Tuple(bs), V::Many(vs)) => {
                let Ty::Tuple(ts) = ty else {
                    panic!("checked printer: tuple pattern on `{ty}`")
                };
                for ((b, t), v) in bs.iter().zip(ts).zip(vs) {
                    self.bind(b, t, v, false);
                }
            }
            (Binder::Tuple(_), V::One(_)) => panic!("checked printer: tuple pattern on a scalar"),
        }
    }

    /// Strict operands, evaluated left to right, each exactly once
    /// (`LANGUAGE.md`, "Evaluation order"). Solidity leaves the order of
    /// operands within one expression unspecified, so when two or more
    /// operands can fail, every such operand but the last is completed into a
    /// temporary before the next one starts.
    fn operands(&mut self, xs: &[&TExpr]) -> Vec<V> {
        let failing: Vec<bool> = xs.iter().map(|x| !cannot_fail(x, self.total_fns)).collect();
        let last = failing.iter().rposition(|f| *f);
        let ordered = failing.iter().filter(|f| **f).count() >= 2;
        xs.iter()
            .enumerate()
            .map(|(i, x)| {
                let v = self.expr(x);
                if ordered && failing[i] && Some(i) != last {
                    self.spill(v, &x.ty)
                } else {
                    v
                }
            })
            .collect()
    }

    fn spill(&mut self, v: V, ty: &Ty) -> V {
        match (v, ty) {
            (V::Many(vs), Ty::Tuple(ts)) if vs.len() == ts.len() => V::Many(
                vs.into_iter()
                    .zip(ts)
                    .map(|(v, t)| self.spill(v, t))
                    .collect(),
            ),
            (V::One(x), _) if self.is_name(&x) => V::One(x),
            (V::One(x), Ty::Tuple(_)) => panic!("checked printer: scalar `{x}` of a tuple type"),
            (V::One(x), ty) => {
                let t = self.temp();
                let d = self.decl(ty);
                self.emit(format!("{d} {t} = {x};"));
                V::One(t)
            }
            (V::Many(_), _) => panic!("checked printer: tuple value of a scalar type"),
        }
    }

    fn is_name(&self, s: &str) -> bool {
        s.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
    }

    /// Fresh locals of type `ty`, declared without a value.
    fn slot(&mut self, ty: &Ty) -> V {
        match ty {
            Ty::Tuple(ts) => V::Many(ts.iter().map(|t| self.slot(t)).collect()),
            t => {
                let n = self.temp();
                let d = self.decl(t);
                self.emit(format!("{d} {n};"));
                V::One(n)
            }
        }
    }

    fn assign(&mut self, slot: &V, v: V, depth: usize) {
        match (slot, v) {
            (V::One(s), V::One(v)) => self.lines.push((depth, format!("{s} = {v};"))),
            (V::Many(ss), V::Many(vs)) => {
                for (s, v) in ss.iter().zip(vs) {
                    self.assign(s, v, depth);
                }
            }
            _ => panic!("checked printer: tuple shape mismatch in a branch"),
        }
    }

    /// Binds a tuple-typed call result to fresh components.
    fn destructure(&mut self, call: String, ty: &Ty) -> V {
        let Ty::Tuple(ts) = ty else {
            return V::One(call);
        };
        let names: Vec<(String, String)> = ts
            .iter()
            .map(|t| {
                if matches!(t, Ty::Tuple(_)) {
                    panic!("checked printer: nested tuple result `{ty}`");
                }
                (self.decl(t), self.temp())
            })
            .collect();
        let decls = names
            .iter()
            .map(|(d, n)| format!("{d} {n}"))
            .collect::<Vec<_>>()
            .join(", ");
        self.emit(format!("({decls}) = {call};"));
        V::Many(names.into_iter().map(|(_, n)| V::One(n)).collect())
    }

    /// `let (a, _) = f(…)` as one Solidity destructuring declaration.
    fn destructure_let(&mut self, binder: &Binder, value: &TExpr) -> bool {
        let (Binder::Tuple(bs), Ty::Tuple(ts), TExprKind::Call(callee, args)) =
            (binder, &value.ty, &value.kind)
        else {
            return false;
        };
        if bs
            .iter()
            .zip(ts)
            .any(|(b, t)| matches!(b, Binder::Tuple(_)) || matches!(t, Ty::Tuple(_)))
        {
            return false;
        }
        let call = self.call(callee, args);
        let slots: Vec<String> = bs
            .iter()
            .map(|b| match b {
                Binder::Bind(id) if self.predeclared.contains(id) => {
                    self.values[id.0 as usize].clone().unwrap().one()
                }
                Binder::Bind(id) => {
                    let binding = &self.bindings[id.0 as usize];
                    let (name, ty) = (binding.name.clone(), binding.ty.clone());
                    let n = self.fresh(&name);
                    self.values[id.0 as usize] = Some(V::One(n.clone()));
                    format!("{} {n}", self.decl(&ty))
                }
                _ => String::new(),
            })
            .collect();
        // `(, ) = f();` is not Solidity: with every slot discarded the call
        // runs as a statement of its own.
        if slots.iter().all(String::is_empty) {
            self.emit(format!("{call};"));
        } else {
            self.emit(format!("({}) = {call};", slots.join(", ")));
        }
        true
    }

    fn call(&mut self, callee: &Callee, args: &[TExpr]) -> String {
        match callee {
            Callee::Route { instance, route } => {
                let h = self.harness.expect("checked printer: a specification call in a route");
                let a = self.operands(&args.iter().collect::<Vec<_>>()).into_iter().map(V::one).collect::<Vec<_>>();
                format!("{}.{}({})", h.instance(instance), sol_sanitize_ident(route), a.join(", "))
            }
            Callee::Query(name) => {
                let h = self.harness.expect("checked printer: a specification call in a route");
                let handler = h.handler.as_deref().expect("checked printer: a query outside an invariant handler");
                let a = self.operands(&args.iter().collect::<Vec<_>>()).into_iter().map(V::one).collect::<Vec<_>>();
                match handler {
                    "" => format!("{name}({})", a.join(", ")),
                    _ => format!("{handler}.{name}({})", a.join(", ")),
                }
            }
            Callee::Trace(read) => {
                let h = self.harness.expect("checked printer: a specification call in a route");
                let handler = h.handler.as_deref().expect("checked printer: a trace read outside an invariant");
                let var = match read {
                    TraceRead::Length => "_traceLen".to_string(),
                    TraceRead::Count(r) => format!("_traceCount_{r}"),
                    TraceRead::LastWas(r) => format!("_traceLast_{r}"),
                };
                match handler {
                    "" => var,
                    _ => format!("{handler}.{var}()"),
                }
            }
            Callee::Pure(r) => {
                // A row `m[k]` is passed as storage with its `m_inner_exists[k]`
                // row; `k` is the operand evaluated in order.
                fn row(a: &TExpr) -> Option<(&TExpr, &TExpr)> {
                    match &a.kind {
                        TExprKind::MapRead(base, k) if matches!(a.ty, Ty::Map(..)) => Some((&**base, &**k)),
                        _ => None,
                    }
                }
                let ops: Vec<&TExpr> = args.iter().map(|a| row(a).map_or(a, |(_, k)| k)).collect();
                let values: Vec<String> = self.operands(&ops).into_iter().map(V::one).collect();
                let lib = r.library.as_deref();
                let exists = self.ctx.lookup_pure_fn_exists_params(&r.name, lib).unwrap_or_default();
                let inner = self.ctx.lookup_pure_fn_inner_exists_params(&r.name, lib).unwrap_or_default();
                let keys = self.ctx.lookup_pure_fn_keys_params(&r.name, lib).unwrap_or_default();
                let at = |ps: &[(usize, String)], i: usize| ps.iter().any(|(j, _)| *j == i);
                let mut actuals = Vec::new();
                for (i, v) in values.into_iter().enumerate() {
                    if let Some((base, k)) = row(&args[i]) {
                        let v = self.spill(V::One(v), &k.ty).one();
                        actuals.push(format!("{}[{v}]", self.expr(base).one()));
                        if at(&exists, i) {
                            actuals.push(format!("{}[{v}]", self.inner_companion(base)));
                        }
                        continue;
                    }
                    actuals.push(v);
                    if at(&exists, i) {
                        actuals.push(self.exists_companion(&args[i]));
                    }
                    if at(&inner, i) {
                        actuals.push(self.inner_companion(&args[i]));
                    }
                    if at(&keys, i) {
                        actuals.push(self.key_array(&args[i]));
                    }
                }
                let name = match &r.library {
                    Some(l) => format!("{l}.{}", r.name),
                    None => r.name.clone(),
                };
                format!("{name}({})", actuals.join(", "))
            }
            Callee::Builtin(id) => self.builtin(*id, args),
        }
    }

    /// The `_exists` companion of a storage map argument.
    fn exists_companion(&self, map: &TExpr) -> String {
        match &map.kind {
            TExprKind::State { member, .. } => format!("{member}_exists"),
            TExprKind::Local(id) => self.sidecars.get(id).cloned().unwrap_or_else(|| {
                panic!("checked printer: map parameter without an `_exists` companion")
            }),
            _ => panic!("checked printer: `_exists` companion of a map place"),
        }
    }

    /// The `_inner_exists` companion of a two-level storage map.
    fn inner_companion(&self, map: &TExpr) -> String {
        match &map.kind {
            TExprKind::State { member, .. } => format!("{member}_inner_exists"),
            TExprKind::Local(id) => self.inner_sidecars.get(id).cloned().unwrap_or_else(|| {
                panic!("checked printer: map parameter without an `_inner_exists` companion")
            }),
            _ => panic!("checked printer: `_inner_exists` companion of a map place"),
        }
    }

    /// The key array of a storage map argument.
    fn key_array(&self, map: &TExpr) -> String {
        match &map.kind {
            TExprKind::State { member, .. } => format!("{member}_keys"),
            TExprKind::Local(id) => self.key_arrays.get(id).cloned().unwrap_or_else(|| {
                panic!("checked printer: map parameter without a key array")
            }),
            _ => panic!("checked printer: key array of a map place"),
        }
    }

    // --- expressions ---

    fn literal(&self, value: U256, negative: bool, ty: &Ty, typed: bool) -> String {
        if matches!(ty, Ty::Scalar(Scalar::Address) | Ty::TypedAddress(_)) && self.harness.is_some() {
            // Test contracts spell an address literal as the source's word.
            return format!("address(uint160(uint256(0x{:016x}{:016x}{:016x}{:016x})))",
                (value.hi >> 64) as u64, value.hi as u64, (value.lo >> 64) as u64, value.lo as u64);
        }
        if matches!(ty, Ty::Scalar(Scalar::Address) | Ty::TypedAddress(_)) {
            return if value == U256::ZERO {
                "address(0)".into()
            } else {
                format!("address(uint160({value}))")
            };
        }
        let digits = if value.hi == 0 {
            value.lo.to_string()
        } else {
            let hex = format!("{:x}{:032x}", value.hi, value.lo);
            // solc reads exactly 40 hex digits as an address literal.
            if hex.len() == 40 {
                format!("0x00{hex}")
            } else {
                format!("0x{hex}")
            }
        };
        if let Ty::Scalar(Scalar::BytesN(n)) = ty {
            return format!("bytes{n}(uint{}({digits}))", u16::from(*n) * 8);
        }
        let n = if negative {
            format!("-{digits}")
        } else {
            digits
        };
        if typed {
            format!("{}({n})", self.base(ty))
        } else if negative {
            format!("({n})")
        } else {
            n
        }
    }

    /// A literal whose Solidity type would otherwise be its mobile type.
    fn typed(&mut self, e: &TExpr) -> String {
        match &e.kind {
            TExprKind::Int { value, negative } => self.literal(*value, *negative, &e.ty, true),
            _ => self.expr(e).one(),
        }
    }

    fn expr(&mut self, e: &TExpr) -> V {
        if let Some(n) = self.subst.get(&e.id) {
            return V::One(n.clone());
        }
        if let Some(call) = self.outlined_macro(e) {
            return V::One(call);
        }
        V::One(match &e.kind {
            TExprKind::Observed { instance, member } => match self.harness {
                Some(h) => format!("{}.{member}()", h.instance(instance)),
                None => panic!("checked printer: a specification read in a route"),
            },
            TExprKind::Int { value, negative } => self.literal(*value, *negative, &e.ty, false),
            TExprKind::Bool(b) => b.to_string(),
            TExprKind::Str(s) => solidity_string_literal(s),
            TExprKind::Bytes(b) => format!("hex\"{}\"", b.iter().map(|x| format!("{x:02x}")).collect::<String>()),
            TExprKind::Local(id) => {
                return self.values[id.0 as usize]
                    .clone()
                    .unwrap_or_else(|| panic!("checked printer: unbound local {id:?}"))
            }
            TExprKind::Const { library, name } => format!("{library}.{name}"),
            TExprKind::Unary(op, a) => {
                let a = self.expr(a).one();
                match op {
                    UnaryOp::Not => format!("!{a}"),
                    UnaryOp::Neg => format!("(-{a})"),
                    UnaryOp::Deref => panic!("checked printer: dereference"),
                }
            }
            TExprKind::Binary(op, a, b) => self.binary(e, op, a, b),
            TExprKind::Convert(Conversion::Check, a) => {
                let x = self.expr(a).one();
                let (bits, signed) = int_of(&e.ty);
                wrap_checked_narrow_cast(&int_sol(bits, signed), &x)
            }
            TExprKind::Convert(_, a) => {
                let x = self.expr(a).one();
                self.convert(x, &a.ty, &e.ty)
            }
            TExprKind::Cast(c, a) => {
                let x = self.expr(a).one();
                self.cast(*c, x, &a.ty)
            }
            TExprKind::If(c, t, f) => return self.if_expr(e, c, t, f),
            TExprKind::Let {
                binder,
                value,
                body,
            } => {
                if !self.destructure_let(binder, value) {
                    let v = self.expr(value);
                    self.bind_let(binder, &value.ty, v);
                }
                return self.expr(body);
            }
            TExprKind::Match(s, arms) => return self.match_expr(e, s, arms),
            TExprKind::Fold(f) => return self.fold(&e.ty, f),
            TExprKind::MapKeys(m) => return V::One(self.key_array(m)),
            TExprKind::Collect(c) => return V::One(self.collect(&e.ty, c)),
            TExprKind::Tuple(xs) => return V::Many(self.operands(&xs.iter().collect::<Vec<_>>())),
            TExprKind::TupleField(a, i) => match self.expr(a) {
                // The other components still evaluate, in order: a failure
                // in one of them still reverts.
                V::Many(vs) if vs.iter().enumerate().any(|(j, v)| j != *i && !self.leaves_named(v)) => {
                    let Ty::Tuple(ts) = &a.ty else { panic!("checked printer: tuple field of `{}`", a.ty) };
                    let mut out = None;
                    for (j, (t, v)) in ts.iter().zip(vs).enumerate() {
                        if j == *i {
                            out = Some(self.settle_v(t, v));
                        } else {
                            self.discard(t, v);
                        }
                    }
                    return out.expect("tuple field in range");
                }
                V::Many(mut vs) => return vs.swap_remove(*i),
                V::One(_) => panic!("checked printer: tuple field of a scalar"),
            },
            TExprKind::Field(a, name) => format!("{}.{}", self.expr(a).one(), sol_field_ident(name)),
            TExprKind::State { member, version } => {
                let frame = self.route_frame();
                match version {
                    StateVersion::Committed if frame.committed.contains(member) => {
                        format!("next_{member}")
                    }
                    _ => member.clone(),
                }
            }
            TExprKind::EntityConst { entity, name } if self.harness.is_some() => {
                if *entity == self.harness.unwrap().entity {
                    name.clone()
                } else {
                    format!("{}.{name}", crate::codegen::solidity::evm::foreign_const::foreign_const_library_name(entity))
                }
            }
            TExprKind::EntityConst { entity, name } => {
                if *entity == self.route_frame().entity {
                    name.clone()
                } else {
                    format!("{}.{name}", crate::codegen::solidity::evm::foreign_const::foreign_const_library_name(entity))
                }
            }
            TExprKind::Msg(field) if field == "sender" && self.harness.is_some() => {
                self.harness.unwrap().msg_sender.clone()
            }
            TExprKind::Sys(field) if field == "origin" && self.harness.is_some_and(|h| h.sys_origin.is_some()) => {
                self.harness.unwrap().sys_origin.clone().unwrap()
            }
            TExprKind::Sys(field) if field == "address" && self.harness.is_some() => {
                self.harness.unwrap().sys_address.clone()
            }
            // In a test, `sys::balance` is the subject's, not the test contract's.
            TExprKind::Sys(field) if field == "balance" && self.harness.is_some() => {
                format!("{}.balance", self.harness.unwrap().sys_address)
            }
            // In a test step, `msg::value` is the value the step's call sends.
            TExprKind::Msg(field) if field == "value" && self.harness.is_some() => {
                match crate::codegen::solidity::core::expr::current_test_call_context() {
                    Some(c) => c.value.unwrap_or_else(|| "0".to_owned()),
                    None => "msg.value".to_owned(),
                }
            }
            TExprKind::Msg(field) if self.harness.is_some() => harness_clock(sol_msg_field(field))
                .unwrap_or_else(|| panic!("checked printer: `msg::{field}`"))
                .to_owned(),
            TExprKind::Sys(field) if self.harness.is_some() => harness_clock(sol_sys_field(field))
                .unwrap_or_else(|| panic!("checked printer: `sys::{field}`"))
                .to_owned(),
            // In the init code of a factory-deployed entity: the deployment's value.
            TExprKind::Msg(field)
                if field == "value" && crate::codegen::solidity::evm::route::init_value_override().is_some() =>
            {
                crate::codegen::solidity::evm::route::init_value_override().unwrap()
            }
            // In a route, or in a member default (printed into the init route).
            TExprKind::Msg(field) => {
                sol_msg_field(field)
                    .unwrap_or_else(|| panic!("checked printer: `msg::{field}`"))
                    .to_owned()
            }
            TExprKind::Sys(field) => {
                sol_sys_field(field)
                    .unwrap_or_else(|| panic!("checked printer: `sys::{field}`"))
                    .to_owned()
            }
            TExprKind::EntityAddress { entity, args } if self.harness.is_some() => {
                // A test contract asks the factory for the CREATE2 prediction.
                let args: Vec<String> =
                    self.operands(&args.iter().collect::<Vec<_>>()).into_iter().map(V::one).collect();
                crate::codegen::evm_harness_factory::format_factory_predict_call(entity, &args)
            }
            TExprKind::EntityAddress { entity, args } => {
                self.route_frame();
                self.entity_address(entity, args)
            }
            TExprKind::MapRead(..) if self.harness.is_some() && observed_getter(e).is_some() => {
                let (instance, member, keys) = observed_getter(e).unwrap();
                let keys = self.operands(&keys).into_iter().map(V::one).collect::<Vec<_>>();
                format!("{}.{member}({})", self.harness.unwrap().instance(instance), keys.join(", "))
            }
            TExprKind::MapRead(m, k) => {
                // The keys of a nested place are evaluated outermost first.
                let (mut base, mut keys) = (&**m, vec![&**k]);
                while let TExprKind::MapRead(m, k) = &base.kind {
                    if self.subst.contains_key(&base.id) {
                        break;
                    }
                    keys.push(k);
                    base = m;
                }
                keys.reverse();
                let mut place = self.expr(base).one();
                for k in self.operands(&keys) {
                    place = format!("{place}[{}]", k.one());
                }
                place
            }
            TExprKind::VecIndex(xs, i) => {
                let bytes = xs.ty == Ty::Scalar(Scalar::Bytes);
                let mut vs = self.operands(&[xs, i]).into_iter().map(V::one);
                let (xs, i) = (vs.next().unwrap(), vs.next().unwrap());
                if bytes {
                    format!("uint8({xs}[{i}])")
                } else {
                    format!("{xs}[{i}]")
                }
            }
            TExprKind::MapContains(m, k) => match &m.kind {
                TExprKind::State { member, .. } => {
                    format!("{member}_exists[{}]", self.expr(k).one())
                }
                TExprKind::Local(id) => {
                    let sidecar = self.sidecars.get(id).cloned().unwrap_or_else(|| {
                        panic!("checked printer: map parameter without an `_exists` companion")
                    });
                    format!("{sidecar}[{}]", self.expr(k).one())
                }
                TExprKind::MapRead(base, outer) => {
                    let sidecar = self.inner_companion(base);
                    let mut vs = self.operands(&[outer, k]).into_iter().map(V::one);
                    let (a, b) = (vs.next().unwrap(), vs.next().unwrap());
                    format!("{sidecar}[{a}][{b}]")
                }
                _ => panic!("checked printer: `.exists` on this map place"),
            },
            TExprKind::Some(a) => {
                let inner = self.expr(a).one();
                let name = self.option_name(&a.ty);
                format!("{name}({{ tag: {name}_Tag.Some, some_0: {inner} }})")
            }
            TExprKind::None => match &e.ty {
                Ty::Option(t) => self.none_literal(t),
                t => panic!("checked printer: `none` of `{t}`"),
            },
            TExprKind::Record { id, fields } => {
                let values = self.operands(&fields.iter().map(|(_, v)| v).collect::<Vec<_>>());
                let fields: Vec<String> = fields
                    .iter()
                    .zip(values)
                    .map(|((n, _), v)| format!("{}: {}", sol_field_ident(n), v.one()))
                    .collect();
                format!("{}({{{}}})", self.nominal(id), fields.join(", "))
            }
            TExprKind::Array(xs) => {
                let Ty::Vec(elem) = &e.ty else {
                    panic!("checked printer: `array(..)` of `{}`", e.ty)
                };
                let values = self.operands(&xs.iter().collect::<Vec<_>>());
                let out = self.local(&e.ty, format!("new {}[]({})", self.base(elem), xs.len()));
                for (i, v) in values.into_iter().enumerate() {
                    self.emit(format!("{out}[{i}] = {};", v.one()));
                }
                out
            }
            TExprKind::Variant { id, variant, args } => {
                let decl = self
                    .ctx
                    .enum_of(id)
                    .unwrap_or_else(|| panic!("checked printer: unknown enum `{}`", id.name));
                if is_payload_enum(&decl) {
                    let args: Vec<String> = self
                        .operands(&args.iter().collect::<Vec<_>>())
                        .into_iter()
                        .map(V::one)
                        .collect();
                    let names = Naming { own: &self.qualifier(id), inside: self.contract() };
                    payload_enum_construct(self.scope_of(id), &decl, variant, self.ctx, names, |i| {
                        args.get(i).cloned()
                    })
                } else {
                    format!("{}.{variant}", self.nominal(id))
                }
            }
            TExprKind::Call(callee, args) => {
                let mut call = self.call(callee, args);
                if matches!(callee, Callee::Builtin(BuiltinId::Sha256Bytes)) && matches!(e.ty, Ty::Vec(_)) {
                    call = format!("_cam_bytes_to_u8s({call})");
                }
                return self.destructure(call, &e.ty);
            }
        })
    }

    fn binary(&mut self, e: &TExpr, op: &BinOp, a: &TExpr, b: &TExpr) -> String {
        match op {
            BinOp::And | BinOp::Or => self.logical(op, a, b),
            _ => {
                let mut vs = self.operands(&[a, b]).into_iter().map(V::one);
                let (l, r) = (vs.next().unwrap(), vs.next().unwrap());
                match op {
                    BinOp::WrappingAdd | BinOp::WrappingSub | BinOp::WrappingMul => {
                        gen_wrapping_call(op, &l, &r, &self.base(&e.ty), self.scratch)
                    }
                    // A shifted literal would take its mobile type.
                    BinOp::Eq | BinOp::Ne
                        if !matches!(a.ty, Ty::Map(..) | Ty::Tuple(_))
                            && is_structural(&self.base(&a.ty), self.route.as_ref().map(|f| f.layout.entity), self.ctx) =>
                    {
                        let owner = self.route.as_ref().map(|f| f.layout.entity);
                        let eq = gen_eq(&self.base(&a.ty), &l, &r, owner, self.ctx, self.scratch);
                        if matches!(op, BinOp::Ne) {
                            format!("(!{eq})")
                        } else {
                            eq
                        }
                    }
                    BinOp::Shl | BinOp::Shr if matches!(a.kind, TExprKind::Int { .. }) => {
                        format!("({} {} {r})", self.typed(a), binop_str(op))
                    }
                    // solc rejects a literal zero divisor at compile time; a
                    // typed zero keeps the runtime panic (0x12) Cambrian means.
                    BinOp::Div | BinOp::Mod
                        if matches!(b.kind, TExprKind::Int { value, .. } if value == U256::ZERO) =>
                    {
                        format!("({l} {} {})", binop_str(op), self.typed(b))
                    }
                    // solc evaluates an operator over two bare numbers as exact
                    // rationals; one typed operand keeps width and rounding.
                    _ if matches!((&a.kind, &b.kind), (TExprKind::Int { .. }, TExprKind::Int { .. })) => {
                        format!("({} {} {r})", self.typed(a), binop_str(op))
                    }
                    _ => format!("({l} {} {r})", binop_str(op)),
                }
            }
        }
    }

    /// `&&` / `||`: the right operand runs only when the left one does not
    /// decide the result, including any statements it needs.
    fn logical(&mut self, op: &BinOp, a: &TExpr, b: &TExpr) -> String {
        let l = self.expr(a).one();
        let (lines, r) = self.block(|p| p.expr(b).one());
        if lines.is_empty() {
            return format!("({l} {} {r})", binop_str(op));
        }
        let t = self.temp();
        self.emit(format!("bool {t} = {l};"));
        let guard = if matches!(op, BinOp::And) {
            t.clone()
        } else {
            format!("!{t}")
        };
        self.emit(format!("if ({guard}) {{"));
        self.lines.extend(lines);
        self.lines.push((self.depth + 1, format!("{t} = {r};")));
        self.emit("}".to_owned());
        t
    }

    /// An integer conversion. A sign change goes through the 256-bit words,
    /// which Solidity requires for a conversion that also changes width.
    fn convert(&self, x: String, from: &Ty, to: &Ty) -> String {
        if from == to || self.base(from) == self.base(to) {
            return x;
        }
        let ((fb, fs), (tb, ts)) = (int_of(from), int_of(to));
        if fs == ts {
            return format!("{}({x})", int_sol(tb, ts));
        }
        let word = |v: String, bits: u16, signed: bool| {
            if bits < 256 {
                format!("{}({v})", int_sol(256, signed))
            } else {
                v
            }
        };
        let flipped = format!("{}({})", int_sol(256, ts), word(x, fb, fs));
        if tb < 256 {
            format!("{}({flipped})", int_sol(tb, ts))
        } else {
            flipped
        }
    }

    fn cast(&self, c: ExplicitCast, x: String, from: &Ty) -> String {
        match c {
            ExplicitCast::Integer {
                source_signed,
                target_bits,
                target_signed,
                ..
            } => {
                let t = int_sol(target_bits, target_signed);
                let v = match (source_signed, target_signed) {
                    (true, false) => format!("{}(int256({x}))", super::types::helper_name("_camI2U")),
                    (false, true) => format!("{}(uint256({x}))", super::types::helper_name("_camU2I")),
                    _ => return wrap_checked_narrow_cast(&t, &x),
                };
                if target_bits < 256 {
                    wrap_checked_narrow_cast(&t, &v)
                } else {
                    v
                }
            }
            ExplicitCast::BooleanToInteger {
                target_bits,
                target_signed,
            } => {
                let t = int_sol(target_bits, target_signed);
                format!("({x} ? {t}(1) : {t}(0))")
            }
            ExplicitCast::IntegerToFixedWord { word_bits, .. } => {
                let w = self.convert(x, from, &Ty::uint(word_bits));
                // An integer literal converts to `bytesN` only through
                // `uintN` (a hex literal of exactly N bytes aside).
                let word = int_sol(word_bits, false);
                let t = w.trim_start_matches('(').trim_end_matches(')');
                let literal = t.chars().all(|c| c.is_ascii_digit())
                    || t.strip_prefix("0x").is_some_and(|h| !h.is_empty() && h.chars().all(|c| c.is_ascii_hexdigit()));
                if literal {
                    format!("bytes{}({word}({w}))", word_bits / 8)
                } else {
                    format!("bytes{}({w})", word_bits / 8)
                }
            }
            ExplicitCast::FixedWordToInteger {
                word_bits,
                target_bits,
            } => {
                let w = format!("{}({x})", int_sol(word_bits, false));
                let t = int_sol(target_bits, false);
                match target_bits.cmp(&word_bits) {
                    std::cmp::Ordering::Equal => w,
                    std::cmp::Ordering::Greater => format!("{t}({w})"),
                    std::cmp::Ordering::Less => wrap_checked_narrow_cast(&t, &w),
                }
            }
            ExplicitCast::IntegerToAddress { .. } => {
                format!("address(uint160({}))", self.convert(x, from, &Ty::U256))
            }
            ExplicitCast::AddressToInteger { target_bits }
                if target_bits < crate::ir::cast::EVM_ADDRESS_BITS =>
            {
                wrap_checked_narrow_cast(
                    &int_sol(target_bits, false),
                    &format!("uint256(uint160({x}))"),
                )
            }
            ExplicitCast::AddressToInteger { target_bits } => {
                format!("{}(uint160({x}))", int_sol(target_bits, false))
            }
            ExplicitCast::EraseAddressEntity | ExplicitCast::RetypeAddress | ExplicitCast::Identity => x,
        }
    }

    fn builtin(&mut self, id: BuiltinId, args: &[TExpr]) -> String {
        let a: Vec<String> = self
            .operands(&args.iter().collect::<Vec<_>>())
            .into_iter()
            .map(V::one)
            .collect();
        match id {
            // `abs` / `sign` are overloaded on the sign, which a bare number
            // does not settle.
            BuiltinId::Math(m @ (MathFn::Abs | MathFn::Sign)) if matches!(args[0].kind, TExprKind::Int { .. }) => {
                gen_std_call_evm("std::math", math_name(m), &[format!("{}({})", self.base(&args[0].ty), a[0])])
            }
            BuiltinId::Math(m) => gen_std_call_evm("std::math", math_name(m), &a),
            BuiltinId::Format => {
                let TExprKind::Str(template) = &args[0].kind else {
                    unreachable!("the checker requires a literal `format` template")
                };
                let pieces = crate::ir::checked::format_pieces(template).expect("the checker validates `format` templates");
                let mut values = args[1..].iter().zip(&a[1..]);
                let parts: Vec<String> = pieces
                    .into_iter()
                    .map(|piece| match piece {
                        FormatPiece::Text(t) => solidity_string_literal(&t),
                        FormatPiece::Hole { width, zero } => {
                            let (arg, v) = values.next().expect("one value per placeholder");
                            match arg.ty {
                                Ty::Scalar(Scalar::String) if width == 0 => v.clone(),
                                Ty::Scalar(Scalar::String) => format!("_cam_fmt_str({v}, {width})"),
                                Ty::Scalar(Scalar::Int(_)) => format!("_cam_fmt_int({v}, {width}, {zero})"),
                                _ => format!("_cam_fmt_dec({v}, false, {width}, {zero})"),
                            }
                        }
                    })
                    .collect();
                match parts.as_slice() {
                    [] => "\"\"".to_owned(),
                    [one] => one.clone(),
                    _ => format!("string.concat({})", parts.join(", ")),
                }
            }
            BuiltinId::Len if matches!(args[0].kind, TExprKind::Observed { .. }) => {
                let TExprKind::Observed { instance, member } = &args[0].kind else { unreachable!() };
                let h = self.harness.expect("checked printer: a specification read in a route");
                format!("{}.{member}Length()", h.instance(instance))
            }
            BuiltinId::Len => match &args[0].ty {
                Ty::Vec(_) => format!("{}.length", a[0]),
                Ty::Map(..) => format!("{}.length", self.key_array(&args[0])),
                _ => format!("bytes({}).length", a[0]),
            },
            BuiltinId::Split => format!("_cam_string_split({}, {})", a[0], a[1]),
            BuiltinId::Sha256Bytes => gen_std_call_evm("std::crypto", "sha256", &a),
            BuiltinId::Hash | BuiltinId::Evm(EvmFn::Keccak256) => {
                format!("uint256(keccak256(abi.encode({})))", self.encode_operands(args, &a))
            }
            BuiltinId::Evm(EvmFn::Ecrecover) => format!(
                "ecrecover(bytes32({}), uint8({}), bytes32({}), bytes32({}))",
                a[0], a[1], a[2], a[3]
            ),
            BuiltinId::Evm(EvmFn::Keccak256Packed) => {
                format!("uint256(keccak256(abi.encodePacked({})))", self.encode_operands(args, &a))
            }
            BuiltinId::Evm(EvmFn::Sha256) => format!("uint256(sha256(abi.encodePacked({})))", self.encode_operands(args, &a)),
            BuiltinId::Evm(EvmFn::Ripemd160) => {
                format!("uint256(uint160(ripemd160(abi.encodePacked({}))))", self.encode_operands(args, &a))
            }
            BuiltinId::Evm(EvmFn::Balance) => format!("{}.balance", a[0]),
            BuiltinId::Evm(EvmFn::CodeSize) => format!("{}.code.length", a[0]),
            BuiltinId::Evm(EvmFn::Blockhash) => format!("uint256(blockhash({}))", a[0]),
            BuiltinId::Evm(EvmFn::EncodeCall) => {
                let mut parts = vec![format!("bytes4(uint32({}))", a[0])];
                parts.extend(a[1..].iter().cloned());
                format!("abi.encodeWithSelector({})", parts.join(", "))
            }
            BuiltinId::Parse { .. } => panic!("checked printer: `parse_*` outside a match subject"),
        }
    }

    fn if_expr(&mut self, e: &TExpr, c: &TExpr, t: &TExpr, f: &TExpr) -> V {
        let cond = self.expr(c).one();
        let branches = [t, f]
            .into_iter()
            .enumerate()
            .map(|(i, arm)| {
                let (lines, value) = self.block(|p| p.expr(arm));
                Branch {
                    cond: (i == 0).then(|| cond.clone()),
                    lines,
                    value,
                }
            })
            .collect();
        self.assemble(e, branches, &[t, f])
    }

    fn match_expr(&mut self, e: &TExpr, s: &TExpr, arms: &[Arm]) -> V {
        let subject = match &s.kind {
            TExprKind::Call(Callee::Builtin(BuiltinId::Parse { bits, signed }), args) => {
                let a: Vec<String> = args.iter().map(|x| self.expr(x).one()).collect();
                let call = gen_std_try_parse_evm(
                    &ParseStrMeta {
                        signed: *signed,
                        bits: *bits,
                    },
                    &a,
                );
                let raw_ty = if *signed { Ty::int(256) } else { Ty::U256 };
                let (ok, raw) = (self.temp(), self.temp());
                self.emit(format!(
                    "(bool {ok}, {} {raw}) = {call};",
                    self.base(&raw_ty)
                ));
                Subject::Parse { ok, raw, raw_ty }
            }
            TExprKind::Local(_) => Subject::Value(self.expr(s).one()),
            _ => {
                let v = self.expr(s).one();
                let t = self.temp();
                let d = self.decl(&s.ty);
                self.emit(format!("{d} {t} = {v};"));
                Subject::Value(t)
            }
        };
        let mut branches = Vec::new();
        let mut bodies = Vec::new();
        for (i, arm) in arms.iter().enumerate() {
            let cond = if i + 1 == arms.len() {
                None
            } else {
                self.arm_cond(&subject, &s.ty, &arm.pattern)
            };
            let last = cond.is_none();
            let (lines, value) = self.block(|p| {
                p.arm_bind(&subject, &s.ty, &arm.pattern);
                p.expr(&arm.body)
            });
            branches.push(Branch { cond, lines, value });
            bodies.push(&arm.body);
            if last {
                break;
            }
        }
        self.assemble(e, branches, &bodies)
    }

    fn arm_cond(&self, s: &Subject, ty: &Ty, p: &ArmPattern) -> Option<String> {
        if let Subject::Parse { ok, .. } = s {
            return match p {
                ArmPattern::Some(_) => Some(ok.clone()),
                ArmPattern::None => Some(format!("!{ok}")),
                _ => None,
            };
        }
        let Subject::Value(s) = s else { unreachable!() };
        Some(match p {
            ArmPattern::Variant { name, .. } => {
                let Ty::Nominal(id) = ty else {
                    panic!("checked printer: variant pattern on `{ty}`")
                };
                if self.payload_enum(id) {
                    format!("{s}.tag == {}_Tag.{name}", self.nominal(id))
                } else {
                    format!("{s} == {}.{name}", self.nominal(id))
                }
            }
            ArmPattern::Int(n) => format!("{s} == {n}"),
            ArmPattern::Bool(true) => s.clone(),
            ArmPattern::Bool(false) => format!("!{s}"),
            ArmPattern::Some(_) | ArmPattern::None => {
                let Ty::Option(inner) = ty else {
                    panic!("checked printer: option pattern on `{ty}`")
                };
                let name = self.option_name(inner);
                if matches!(p, ArmPattern::Some(_)) {
                    option_tag_some_cond(s, &name)
                } else {
                    option_tag_none_cond(s, &name)
                }
            }
            ArmPattern::Bind(_) | ArmPattern::Wildcard => return None,
        })
    }

    fn arm_bind(&mut self, s: &Subject, ty: &Ty, p: &ArmPattern) {
        match (s, p) {
            (Subject::Parse { raw, raw_ty, .. }, ArmPattern::Some(b)) => {
                let Ty::Option(inner) = ty else {
                    unreachable!()
                };
                let v = self.convert(raw.clone(), raw_ty, inner);
                self.bind(b, inner, V::One(v), true);
            }
            (Subject::Parse { .. }, _) => {}
            (Subject::Value(s), ArmPattern::Variant { name, fields }) => {
                let decl = match ty {
                    Ty::Nominal(id) => self.ctx.enum_of(id),
                    _ => None,
                }
                .unwrap_or_else(|| panic!("checked printer: payload variant `{name}` of `{ty}`"));
                for (i, b) in fields.iter().enumerate() {
                    let v = format!("{s}.{}", payload_enum_field_name(&decl, name, i));
                    match b {
                        // The subject is a name and its payload is never
                        // written, so a binding reads the field in place.
                        Binder::Bind(id) if self.is_name(s) => {
                            self.values[id.0 as usize] = Some(V::One(v));
                        }
                        _ => {
                            let ty = self.binder_ty(b);
                            self.bind(b, &ty, V::One(v), true);
                        }
                    }
                }
            }
            (Subject::Value(s), ArmPattern::Some(b)) => {
                let Ty::Option(inner) = ty else {
                    unreachable!()
                };
                self.bind(b, inner, V::One(format!("{s}.some_0")), true);
            }
            (Subject::Value(s), ArmPattern::Bind(id)) => {
                self.bind(&Binder::Bind(*id), ty, V::One(s.clone()), true)
            }
            _ => {}
        }
    }

    fn binder_ty(&self, b: &Binder) -> Ty {
        match b {
            Binder::Bind(id) => self.bindings[id.0 as usize].ty.clone(),
            Binder::Wildcard => Ty::U256,
            Binder::Tuple(_) => panic!("checked printer: tuple pattern on an enum payload"),
        }
    }

    /// A conditional value: a ternary when no branch needs statements, else a
    /// temporary assigned in an `if` chain.
    fn assemble(&mut self, e: &TExpr, mut branches: Vec<Branch>, bodies: &[&TExpr]) -> V {
        if branches.len() == 1 {
            let b = branches.pop().unwrap();
            for (d, l) in b.lines {
                self.lines.push((d - 1, l));
            }
            return b.value;
        }
        let tuple = matches!(e.ty, Ty::Tuple(_));
        if !tuple && branches.iter().all(|b| b.lines.is_empty()) {
            let ty = &e.ty;
            let mut values: Vec<String> = branches
                .iter()
                .zip(bodies)
                .map(|(b, body)| match &body.kind {
                    // A bare literal branch would take its mobile type.
                    TExprKind::Int { value, negative } => self.literal(*value, *negative, ty, true),
                    _ => b.value.clone().one(),
                })
                .collect();
            let mut acc = values.pop().unwrap();
            for (b, v) in branches.iter().zip(values).rev() {
                acc = format!("({} ? {v} : {acc})", b.cond.as_ref().unwrap());
            }
            return V::One(acc);
        }
        let slot = self.slot(&e.ty);
        let depth = self.depth;
        for (i, b) in branches.into_iter().enumerate() {
            let head = match (b.cond.as_deref().map(unparen), i) {
                (Some(c), 0) => format!("if ({c}) {{"),
                (Some(c), _) => format!("}} else if ({c}) {{"),
                (None, _) => "} else {".to_owned(),
            };
            self.emit(head);
            self.lines.extend(b.lines);
            self.assign(&slot, b.value, depth + 1);
        }
        self.emit("}".to_owned());
        slot
    }
}

enum Loop {
    Range { start: String, end: String, ty: Ty },
    /// `map` reads `map[xs[i]]` instead of `xs[i]`.
    Vec { xs: String, n: String, elem: Ty, map: Option<String> },
    /// `(keys[i], map[keys[i]])`.
    Entries { keys: String, n: String, elem: Ty, map: String },
}

impl Loop {
    fn elem(&self) -> &Ty {
        match self {
            Loop::Range { ty, .. } => ty,
            Loop::Vec { elem, .. } | Loop::Entries { elem, .. } => elem,
        }
    }
}

/// Whether map parameter `id` is read other than as the base of a key loop.
fn reads_besides_keys(body: &TExpr, id: BindingId) -> bool {
    let mut bases = HashSet::new();
    body.any(&mut |n| {
        let iters = match &n.kind {
            TExprKind::Fold(f) => vec![&f.iter],
            TExprKind::Collect(c) => vec![&c.iter],
            _ => vec![],
        };
        for it in iters {
            if let Iter::Keys(m) = it {
                bases.insert(m.id);
            }
        }
        false
    });
    body.any(&mut |n| matches!(n.kind, TExprKind::Local(b) if b == id) && !bases.contains(&n.id))
}

fn binds_used(b: &Binder, reads: &[&TExpr]) -> bool {
    match b {
        Binder::Bind(id) => reads
            .iter()
            .any(|e| e.any(&mut |n| matches!(n.kind, TExprKind::Local(x) if x == *id))),
        Binder::Tuple(bs) => bs.iter().any(|b| binds_used(b, reads)),
        Binder::Wildcard => false,
    }
}

/// How a Foundry test contract names what a specification expression reads
/// (P11b-6e-3): the subject and the peers / invariant instances as contract
/// expressions, the call context of the step, and the invariant handler.
pub(crate) struct HarnessFrame {
    /// The entity under test: its constants are the test contract's own.
    pub entity: String,
    pub subject: String,
    pub instances: HashMap<String, String>,
    pub msg_sender: String,
    pub sys_address: String,
    /// The `sys { origin }` in force: Foundry pranks it onto calls, but the
    /// test contract's own `tx.origin` stays the default.
    pub sys_origin: Option<String>,
    pub handler: Option<String>,
}

impl HarnessFrame {
    fn instance(&self, instance: &Option<String>) -> &str {
        match instance {
            None => &self.subject,
            Some(name) => self
                .instances
                .get(name)
                .unwrap_or_else(|| panic!("checked printer: no contract for instance `{name}`")),
        }
    }
}

/// `m[k1][k2]…` over an observed member: the public getter `var.m(k1, k2, …)`.
fn observed_getter(e: &TExpr) -> Option<(&Option<String>, &str, Vec<&TExpr>)> {
    let mut keys = Vec::new();
    let mut at = e;
    loop {
        match &at.kind {
            TExprKind::MapRead(base, k) => {
                keys.push(&**k);
                at = base;
            }
            TExprKind::Observed { instance, member } => {
                keys.reverse();
                return Some((instance, member, keys));
            }
            _ => return None,
        }
    }
}

/// `e` reads the length or keys of a map reached through `m[k]`: EVM keeps a
/// key array for member maps only.
pub(crate) fn lists_inner_map(e: &TExpr) -> bool {
    let inner = |m: &TExpr| matches!(m.kind, TExprKind::MapRead(..));
    let iter = |i: &Iter| matches!(i, Iter::Keys(m) | Iter::Values(m) | Iter::Entries(m) if inner(m));
    e.any(&mut |n| match &n.kind {
        TExprKind::Call(Callee::Builtin(BuiltinId::Len), xs) => matches!(xs[0].ty, Ty::Map(..)) && inner(&xs[0]),
        TExprKind::MapKeys(m) => inner(m),
        TExprKind::Fold(f) => iter(&f.iter),
        TExprKind::Collect(c) => iter(&c.iter),
        _ => false,
    })
}

pub(crate) const INNER_MAP_KEYS: &str =
    "it needs the length or keys of an inner map, and only a member map keeps a key array";

/// Whether the harness frame prints `e`, or why not. A whole map, `Vec`,
/// record or tuple member has no getter that returns it, nor does an element
/// of a `Vec` member (the array is internal; only `<v>Length()` is public),
/// and a `pure fn` cannot take another contract's storage.
pub(crate) fn spec_printable(e: &TExpr) -> Result<(), &'static str> {
    fn walk(e: &TExpr, under: Option<&TExpr>) -> Result<(), &'static str> {
        if let TExprKind::Observed { .. } = &e.kind {
            let word = !matches!(e.ty, Ty::Map(..) | Ty::Vec(_) | Ty::Tuple(_))
                && !matches!(&e.ty, Ty::Nominal(id) if id.kind == crate::ir::ty::NominalKind::Record);
            let read = match under.map(|u| &u.kind) {
                Some(TExprKind::MapRead(b, _)) => std::ptr::eq(&**b, e),
                Some(TExprKind::Call(Callee::Builtin(BuiltinId::Len), a)) => matches!(e.ty, Ty::Vec(_)) && std::ptr::eq(&a[0], e),
                _ => false,
            };
            if !word && !read {
                return Err("a whole map, `Vec`, record or tuple member, or an element of a `Vec` member, has no getter form in a test contract");
            }
        }
        if matches!(&e.kind, TExprKind::MapContains(m, _) if observed_getter(m).is_some()) {
            return Err("`.exists` and `.contains` on a map have no getter form in a test contract");
        }
        if let TExprKind::Call(Callee::Pure(_), args) = &e.kind {
            if args.iter().any(|a| observed_getter(a).is_some() && matches!(a.ty, Ty::Map(..))) {
                return Err("a `pure fn` cannot take another contract's storage map");
            }
        }
        for c in e.children() {
            walk(c, Some(e))?;
        }
        Ok(())
    }
    if lists_inner_map(e) {
        return Err(INNER_MAP_KEYS);
    }
    walk(e, None)
}

/// Whether an invariant check runs inside its entity — the test-only
/// `<E>_CamHarness` subclass (P11b-6f, owner decision 2c) — where its reads
/// are the entity's own storage: a whole map, a `pure fn` over a member map,
/// a fold over its keys. `Ok` names the instance it reads (`None`: the
/// subject); `Err` says why it cannot.
pub(crate) fn entity_check_instance(e: &TExpr, ctx: &EvmCtx) -> Result<Option<String>, &'static str> {
    let row_to_keys = |n: &TExpr| match &n.kind {
        TExprKind::Call(Callee::Pure(f), args) => ctx
            .lookup_pure_fn_keys_params(&f.name, f.library.as_deref())
            .unwrap_or_default()
            .iter()
            .any(|(i, _)| matches!(args[*i].kind, TExprKind::MapRead(..))),
        _ => false,
    };
    if lists_inner_map(e) || e.any(&mut |n| row_to_keys(n)) {
        return Err(INNER_MAP_KEYS);
    }
    fn bound(b: &Binder, out: &mut HashSet<BindingId>) {
        match b {
            Binder::Bind(id) => {
                out.insert(*id);
            }
            Binder::Wildcard => {}
            Binder::Tuple(bs) => bs.iter().for_each(|b| bound(b, out)),
        }
    }
    let mut inner = HashSet::new();
    e.any(&mut |n| {
        match &n.kind {
            TExprKind::Let { binder, .. } => bound(binder, &mut inner),
            TExprKind::Fold(f) => {
                bound(&f.acc, &mut inner);
                bound(&f.item, &mut inner);
                f.stages.iter().for_each(|s| if let Stage::Filter(b, _) | Stage::Map(b, _) = s { bound(b, &mut inner) });
            }
            TExprKind::Collect(c) => {
                bound(&c.item, &mut inner);
                c.stages.iter().for_each(|s| if let Stage::Filter(b, _) | Stage::Map(b, _) = s { bound(b, &mut inner) });
            }
            TExprKind::Match(_, arms) => arms.iter().for_each(|a| {
                if let ArmPattern::Variant { fields, .. } = &a.pattern {
                    fields.iter().for_each(|b| bound(b, &mut inner));
                }
            }),
            _ => {}
        }
        false
    });
    let mut inst: Option<Option<String>> = None;
    let mut why = None;
    e.any(&mut |n| {
        let read = match &n.kind {
            TExprKind::Observed { instance, .. } | TExprKind::Call(Callee::Route { instance, .. }, _) => Some(instance),
            TExprKind::Call(Callee::Query(_) | Callee::Trace(_), _) => {
                why = Some("it reads the invariant handler");
                return true;
            }
            TExprKind::Msg(_) | TExprKind::Sys(_) | TExprKind::EntityAddress { .. } => {
                why = Some("it reads the call context");
                return true;
            }
            TExprKind::Local(id) if !inner.contains(id) => {
                why = Some("it reads a value bound outside the check");
                return true;
            }
            _ => None,
        };
        if let Some(i) = read {
            match &inst {
                None => inst = Some(i.clone()),
                Some(j) if j != i => {
                    why = Some("it reads more than one contract");
                    return true;
                }
                _ => {}
            }
        }
        false
    });
    match why {
        Some(w) => Err(w),
        None => Ok(inst.flatten()),
    }
}

/// An invariant check printed inside its entity (see
/// [`entity_check_instance`]): the route printer over the entity's storage,
/// a route call through `this`.
pub(crate) fn print_entity_check(
    e: &TExpr,
    bindings: &[Binding],
    layout: RouteLayout<'_>,
    total_fns: &HashSet<PureFnRef>,
    ctx: &EvmCtx,
    scratch: &RefCell<EmitScratch>,
) -> (Vec<String>, String) {
    fn to_state(e: &mut TExpr) {
        if let TExprKind::Observed { member, .. } = &e.kind {
            e.kind = TExprKind::State { member: member.clone(), version: StateVersion::Entry };
            return;
        }
        e.children_mut().into_iter().for_each(to_state);
    }
    let mut e = e.clone();
    let instance = entity_check_instance(&e, ctx).expect("checked printer: validation refuses a check its entity cannot print (X01)");
    to_state(&mut e);
    let frame = HarnessFrame {
        entity: layout.entity.name.clone(),
        subject: "this".into(),
        instances: instance.into_iter().map(|i| (i, "this".to_string())).collect(),
        msg_sender: "msg.sender".into(),
        sys_address: "address(this)".into(),
        sys_origin: None,
        handler: None,
    };
    let mut p = Printer {
        bindings,
        total_fns,
        scopes: vec![layout.members.clone()],
        route: Some(RouteFrame {
            entity: layout.entity.name.clone(),
            committed: HashSet::new(),
            written: false,
            layout,
            loops: HashMap::new(),
        }),
        hoist: None,
        outer: HashSet::new(),
        sidecars: HashMap::new(),
        inner_sidecars: HashMap::new(),
        key_arrays: HashMap::new(),
        ctx,
        scratch,
        values: vec![None; bindings.len()],
        predeclared: HashSet::new(),
        subst: HashMap::new(),
        tmp: 0,
        lines: Vec::new(),
        depth: 0,
        harness: Some(&frame),
        macros: None,
        skip_root: None,
        contract: None,
    };
    let v = p.expr(&e).one();
    (p.lines.into_iter().map(|(_, l)| l).collect(), v)
}

/// Whether printing `e` in a test contract needs evaluation-order statements
/// before it (two fallible calls under one operator). An invariant position
/// hosts them; a `test` / `fuzz` / `property` step does not yet, so validation
/// refuses such a position (X01) instead of the harness failing.
pub(crate) fn spec_needs_statements(
    e: &TExpr,
    bindings: &[Binding],
    subject: &str,
    total_fns: &HashSet<PureFnRef>,
    ctx: &EvmCtx,
) -> bool {
    let mut instances = HashMap::new();
    e.any(&mut |n| {
        let inst = match &n.kind {
            TExprKind::Observed { instance: Some(i), .. } => Some(i),
            TExprKind::Call(Callee::Route { instance: Some(i), .. }, _) => Some(i),
            _ => None,
        };
        if let Some(i) = inst {
            instances.insert(i.clone(), format!("_{i}"));
        }
        false
    });
    let names: HashMap<String, Vec<String>> = bindings
        .iter()
        .map(|b| {
            let n = match &b.ty {
                Ty::Tuple(ts) => (0..ts.len()).map(|i| format!("{}_{i}", b.name)).collect(),
                _ => vec![b.name.clone()],
            };
            (b.name.clone(), n)
        })
        .collect();
    let frame = HarnessFrame {
        entity: subject.to_owned(),
        subject: "_subject".into(),
        instances,
        msg_sender: "msg.sender".into(),
        sys_address: "address(_subject)".into(),
        sys_origin: None,
        handler: Some("_handler".into()),
    };
    let scratch = RefCell::new(EmitScratch::new());
    !print_spec_expr(e, bindings, &names, &frame, total_fns, ctx, &scratch).0.is_empty()
}

/// A specification expression printed for a Foundry test contract: the lines
/// it needs before it (evaluation-order temporaries) and the expression.
pub(crate) fn print_spec_expr(
    e: &TExpr,
    bindings: &[Binding],
    names: &HashMap<String, Vec<String>>,
    frame: &HarnessFrame,
    total_fns: &HashSet<PureFnRef>,
    ctx: &EvmCtx,
    scratch: &RefCell<EmitScratch>,
) -> (Vec<String>, String) {
    let (lines, v, _) = print_spec_expr_from(e, bindings, names, frame, total_fns, ctx, scratch, 0);
    (lines, v)
}

/// [`print_spec_expr`] for one of several expressions whose statements share
/// a Solidity function: its temporaries are numbered from `first_tmp`, and
/// the next free number comes back.
#[allow(clippy::too_many_arguments)]
pub(crate) fn print_spec_expr_from(
    e: &TExpr,
    bindings: &[Binding],
    names: &HashMap<String, Vec<String>>,
    frame: &HarnessFrame,
    total_fns: &HashSet<PureFnRef>,
    ctx: &EvmCtx,
    scratch: &RefCell<EmitScratch>,
    first_tmp: usize,
) -> (Vec<String>, String, usize) {
    let mut p = Printer {
        bindings,
        total_fns,
        route: None,
        hoist: None,
        outer: HashSet::new(),
        sidecars: HashMap::new(),
        inner_sidecars: HashMap::new(),
        key_arrays: HashMap::new(),
        ctx,
        scratch,
        values: bindings
            .iter()
            .map(|b| {
                names.get(&b.name).map(|n| match n.as_slice() {
                    [one] => V::One(one.clone()),
                    many => V::Many(many.iter().cloned().map(V::One).collect()),
                })
            })
            .collect(),
        predeclared: HashSet::new(),
        subst: HashMap::new(),
        scopes: vec![names.values().flatten().cloned().collect()],
        tmp: first_tmp,
        lines: Vec::new(),
        depth: 0,
        harness: Some(frame),
        macros: None,
        skip_root: None,
        contract: None,
    };
    let v = p.expr(e).one();
    let next = p.tmp;
    (p.lines.into_iter().map(|(_, l)| l).collect(), v, next)
}

#[cfg(test)]
mod name_tests {
    use super::*;

    #[test]
    fn route_params_avoid_members_and_each_other() {
        let members = vec!["m_x".to_string(), "_after".to_string()];
        assert_eq!(route_param_names(&members, ["after", "m_x", "y"]), ["_after_1", "m_x_1", "y"]);
        assert_eq!(route_param_names(&[], ["after", "_after"]), ["_after", "_after_1"]);
        assert_eq!(route_param_names(&[], ["_after", "after"]), ["_after", "_after_1"]);
    }

    #[test]
    fn distinct_names_keep_first_spelling() {
        assert_eq!(distinct_names(&["a_".to_string()], ["a_".into(), "b".into(), "b".into()]), ["a__1", "b", "b_1"]);
    }
}

#[cfg(test)]
mod spec_frame_tests {
    use super::*;
    use crate::ast::TestStep;

    /// Each `expect return` value of the test `t`, printed through the frame.
    fn printed(src: &str) -> Vec<String> {
        let mut program = crate::ProgramParser::new().parse(src).expect("parses");
        crate::ast::normalize_program_types(&mut program);
        let specs = crate::ir::checked::check_specs(&program, crate::target::Domain::Evm);
        assert!(specs.errors.is_empty(), "{:?}", specs.errors);
        let spec = &specs.specs[0];
        let ctx = EvmCtx::build(&program, true, true);
        let scratch = RefCell::new(EmitScratch::new());
        let frame = HarnessFrame {
            entity: "C".into(),
            subject: "_c".into(),
            instances: [("p".to_string(), "_peer_p".to_string())].into(),
            msg_sender: "address(this)".into(),
            sys_address: "address(_c)".into(),
            sys_origin: None,
            handler: None,
        };
        let names = [("k".to_string(), vec!["k".to_string()]), ("p".to_string(), vec!["address(_peer_p)".to_string()])].into();
        program.tests[0]
            .body
            .iter()
            .filter_map(|s| match s {
                TestStep::ExpectReturn { value } => Some(value),
                _ => None,
            })
            .map(|v| {
                let e = &spec.exprs[&v.id];
                assert_eq!(spec_printable(e), Ok(()));
                let (lines, out) = print_spec_expr(e, &spec.bindings, &names, &frame, &HashSet::new(), &ctx, &scratch);
                assert!(lines.is_empty(), "{lines:?}");
                out
            })
            .collect()
    }

    #[test]
    fn specification_reads_print_as_getters_and_calls() {
        let src = r#"
entity C {
    routes {
        #[factory_only] constructor() => []
        view get() -> U256 => [ return(m_v) ]
        view who() -> address => [ return(msg::sender) ]
        view len() -> usize => [ return(m_xs.len()) ]
        view nested(a: address, b: address) -> U256 => [ return(m_m[a][b]) ]
    }
    m_v: U256 { in constructor() => 0 }
    m_xs: Vec<U256> { in constructor() => array() }
    m_m: HashMap<address, HashMap<address, U256>> { in constructor() => {} }
}
test "t" for C {
    deploy p = C()
    let k = 0x0000000000000000000000000000000000000000000000000000000000000007
    call get()
    expect return m_v + 1
    call len()
    expect return m_xs.len()
    call nested(k, k)
    expect return m_m[k][k]
    call who()
    expect return msg::sender
    call get()
    expect return p.m_v
}
"#;
        assert_eq!(
            printed(src),
            vec!["(_c.m_v() + 1)", "_c.m_xsLength()", "_c.m_m(k, k)", "address(this)", "_peer_p.m_v()"]
        );
    }
}

impl Printer<'_> {
    /// `e` as a call to its macro's internal function, when `e` is the root of
    /// an `@macro(..)` expansion evaluated before the phase commits: storage
    /// then holds the entry values the expansion reads, so a function reading
    /// storage computes the same value. The function is printed once per
    /// contract, from the first expansion that is outlined. `None` keeps the
    /// expansion inline: once the phase has written storage, inside a
    /// snapshotted loop, or when the body reads a committed value or passes a
    /// map or a tuple.
    fn outlined_macro(&mut self, e: &TExpr) -> Option<String> {
        if self.skip_root == Some(e.id) {
            return None;
        }
        let info = self.macros?.get(&e.id)?.clone();
        let frame = self.route.as_ref()?;
        // Storage holds the phase's entry values until its commit is written.
        if frame.written || !frame.loops.is_empty() || self.harness.is_some() {
            return None;
        }
        let mut params: Vec<(BindingId, &TExpr)> = Vec::new();
        let mut body = e;
        for _ in 0..info.params {
            match &body.kind {
                TExprKind::Let { binder: Binder::Bind(id), value, body: rest } => {
                    params.push((*id, &**value));
                    body = rest;
                }
                _ => return None,
            }
        }
        fn has_map_or_tuple(t: &Ty) -> bool {
            match t {
                Ty::Map(..) | Ty::Tuple(_) => true,
                Ty::Vec(x) | Ty::Option(x) => has_map_or_tuple(x),
                _ => false,
            }
        }
        if has_map_or_tuple(&body.ty) || params.iter().any(|(id, _)| has_map_or_tuple(&self.bindings[id.0 as usize].ty)) {
            return None;
        }
        fn all(x: &TExpr, f: &mut impl FnMut(&TExpr) -> bool) -> bool {
            f(x) && x.children().into_iter().all(|c| all(c, f))
        }
        // Nothing in the expansion stands for a snapshot, and the body reads
        // only entry values.
        let subst = &self.subst;
        if !all(e, &mut |x| !subst.contains_key(&x.id)) {
            return None;
        }
        let only_entry_reads = all(body, &mut |x| match &x.kind {
            TExprKind::State { version: StateVersion::Committed, .. } | TExprKind::Observed { .. } => false,
            TExprKind::Call(Callee::Pure(_) | Callee::Builtin(_), _) => true,
            TExprKind::Call(..) => false,
            _ => true,
        });
        if !only_entry_reads {
            return None;
        }
        let entity = frame.entity.clone();
        let base = format!("_cam_macro_{}", sol_sanitize_ident(&info.name));
        let sig = params
            .iter()
            .map(|(id, _)| self.decl(&self.bindings[id.0 as usize].ty))
            .chain(std::iter::once(self.decl(&body.ty)))
            .collect::<Vec<_>>()
            .join(",");
        let (name, new) = self.scratch.borrow_mut().macro_fn_name(&entity, &base, &sig);
        // The arguments, in order, as the expansion's `Let`s evaluate them.
        let values: Vec<&TExpr> = params.iter().map(|(_, v)| *v).collect();
        let args: Vec<String> = self.operands(&values).into_iter().map(V::one).collect();
        if new {
            let text = self.macro_fn_text(&name, &params, body);
            self.scratch.borrow_mut().record_macro_fn(&entity, &name, text);
        }
        Some(format!("{name}({})", args.join(", ")))
    }

    /// `function <name>(<params>) internal view returns (<result>)` with `body`,
    /// printed before any commit.
    fn macro_fn_text(&self, name: &str, params: &[(BindingId, &TExpr)], body: &TExpr) -> String {
        let frame = self.route.as_ref().expect("macro outside a route");
        let mut p = Printer {
            bindings: self.bindings,
            total_fns: self.total_fns,
            route: Some(RouteFrame {
                entity: frame.entity.clone(),
                committed: HashSet::new(),
                written: false,
                layout: frame.layout.clone(),
                loops: HashMap::new(),
            }),
            hoist: None,
            outer: HashSet::new(),
            sidecars: HashMap::new(),
            inner_sidecars: HashMap::new(),
            key_arrays: HashMap::new(),
            ctx: self.ctx,
            scratch: self.scratch,
            values: vec![None; self.bindings.len()],
            predeclared: HashSet::new(),
            subst: HashMap::new(),
            scopes: vec![frame.layout.members.clone()],
            tmp: 0,
            lines: Vec::new(),
            depth: 0,
            harness: None,
            macros: self.macros,
            skip_root: Some(body.id),
            contract: None,
        };
        let mut sig = Vec::new();
        for (id, _) in params {
            let b = &self.bindings[id.0 as usize];
            let n = p.fresh(&b.name);
            p.scopes.last_mut().unwrap().push(n.clone());
            sig.push(format!("{} {n}", p.decl(&b.ty)));
            p.values[id.0 as usize] = Some(V::One(n));
        }
        let v = p.expr(body).one();
        let result = p.decl(&body.ty);
        let mut out = format!("    function {name}({}) internal view returns ({result}) {{\n", sig.join(", "));
        for (depth, line) in &p.lines {
            if !line.is_empty() {
                out.push_str(&"    ".repeat(depth + 2));
                out.push_str(line);
            }
            out.push('\n');
        }
        out.push_str(&format!("        return {v};\n    }}\n"));
        out
    }
}
