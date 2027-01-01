// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! Member transform definitions on the checked IR (P11b-6f).
//!
//! A transform `def` takes the phase's entry state `s`, the message context
//! and the instance, the route's arguments under the transform's own names,
//! and the values earlier phases captured. It returns the member's new value:
//! the transform's term, `s.m ++ [x]` for a `push`, or the member map after
//! its storage operations. A map member that keeps a key list also gets the
//! list after the same operations ([`print_keys_update`]), which the route
//! writes next to the map.

use std::collections::{HashMap, HashSet};

use super::expr::{Env, Printer, TransformFrame, COMMITTED, R};
use crate::ir::checked::{ArmPattern, Binder, Binding, CheckedTransform, StateVersion, TExpr, TExprKind, Update};
use crate::ir::place::{Place, StorageOp};

type Op = StorageOp<TExpr, Binder>;

/// What a transform definition needs besides the transform.
pub(crate) struct TransformDef<'a> {
    pub program: &'a crate::ast::Program,
    pub entity: &'a str,
    pub identity: &'a [String],
    pub bindings: &'a [Binding],
    pub nat: bool,
    pub overflow_panic: bool,
    pub failing_pures: &'a HashSet<String>,
    /// `^m` of a member this phase transforms: the call of its definition and
    /// whether that definition returns `RouteResult`.
    pub committed: HashMap<String, (String, bool)>,
    /// The names those calls pass (the route's arguments and the captures).
    pub call_args: Vec<String>,
}

impl TransformDef<'_> {
    fn env<'f>(&'f self, frame: &'f TransformFrame) -> Env<'f> {
        Env {
            program: self.program,
            entity: self.entity,
            identity: self.identity,
            bindings: self.bindings,
            nat: self.nat,
            overflow_panic: self.overflow_panic,
            failing_pures: self.failing_pures,
            spec: None,
            transform: Some(frame),
            inline_init: false,
        }
    }
}

/// The body of a member transform's definition: a plain term, or, when the
/// definition returns `RouteResult` (`fail`), a `do` block whose nested
/// actions are the failing calls and operations.
pub(crate) fn print_transform_body(def: &TransformDef<'_>, t: &CheckedTransform, fail: bool) -> R<String> {
    let (committed, hoisted) = hoist_shadowed_committed(def, t)?;
    let frame = TransformFrame { committed };
    let env = def.env(&frame);
    let mut p = Printer::new(&env);
    let member = format!("{COMMITTED}.{}", t.member);
    let mut term = match &t.update {
        Update::Value(e) => p.expr(e)?,
        Update::Push(x) => format!("({member} ++ [{}])", p.expr(x)?),
        Update::Map(ops) => {
            let mut fresh = 0;
            map_ops(&mut p, ops, member, &mut fresh)?
        }
    };
    for (name, call) in hoisted.iter().rev() {
        term = format!("(let {name} := {call}; {term})");
    }
    Ok(match (fail, p.lifted) {
        (true, true) => format!("do pure ({term})"),
        (true, false) => format!("pure ({term})"),
        (false, false) => term,
        (false, true) => return Err("a transform that can fail in a definition that cannot"),
    })
}

/// `^m` reads a sibling transform's definition applied to this definition's
/// argument names. A local of the body that rebinds one of those names would
/// change what the call receives, so such a body reads each `^m` through a
/// binder taken before its own locals. A sibling that can fail would move its
/// failure ahead of the body's own, so that case is refused.
#[allow(clippy::type_complexity)]
fn hoist_shadowed_committed(
    def: &TransformDef<'_>,
    t: &CheckedTransform,
) -> R<(HashMap<String, (String, bool)>, Vec<(String, String)>)> {
    let mut committed = def.committed.clone();
    let body = match &t.update {
        Update::Value(e) | Update::Push(e) => e,
        Update::Map(_) => return Ok((committed, Vec::new())),
    };
    let frame = TransformFrame { committed: HashMap::new() };
    let env = def.env(&frame);
    let mut bound = Vec::new();
    body.any(&mut |n| {
        let mut binders: Vec<&Binder> = Vec::new();
        match &n.kind {
            TExprKind::Let { binder, .. } => binders.push(binder),
            TExprKind::Match(_, arms) => {
                for arm in arms {
                    match &arm.pattern {
                        ArmPattern::Variant { fields, .. } => binders.extend(fields),
                        ArmPattern::Some(b) => binders.push(b),
                        ArmPattern::Bind(id) => bound.push(env.name(*id)),
                        _ => {}
                    }
                }
            }
            TExprKind::Fold(f) => {
                binders.extend([&f.acc, &f.item]);
                binders.extend(f.stages.iter().filter_map(stage_binder));
            }
            TExprKind::Collect(c) => {
                binders.push(&c.item);
                binders.extend(c.stages.iter().filter_map(stage_binder));
            }
            _ => {}
        }
        for b in binders {
            binder_names(&env, b, &mut bound);
        }
        false
    });
    if !bound.iter().any(|b| def.call_args.contains(b)) {
        return Ok((committed, Vec::new()));
    }
    let mut read: Vec<String> = Vec::new();
    body.any(&mut |n| {
        if let TExprKind::State { member, version: StateVersion::Committed } = &n.kind {
            if committed.contains_key(member) && !read.contains(member) {
                read.push(member.clone());
            }
        }
        false
    });
    let mut hoisted = Vec::new();
    for member in read {
        let entry = committed.get_mut(&member).expect("read of a committed member");
        if entry.1 {
            return Err("`^m` of a transform that can fail, in a body whose local rebinds a route argument");
        }
        let name = format!("«^{member}»");
        hoisted.push((name.clone(), std::mem::replace(&mut entry.0, name)));
    }
    Ok((committed, hoisted))
}

fn stage_binder(stage: &crate::ir::checked::Stage) -> Option<&Binder> {
    match stage {
        crate::ir::checked::Stage::Filter(b, _) | crate::ir::checked::Stage::Map(b, _) => Some(b),
        _ => None,
    }
}

fn binder_names(env: &Env<'_>, b: &Binder, out: &mut Vec<String>) {
    match b {
        Binder::Bind(id) => out.push(env.name(*id)),
        Binder::Wildcard => {}
        Binder::Tuple(items) => items.iter().for_each(|b| binder_names(env, b, out)),
    }
}

/// The member's key list after a map transform, starting from `s.m_keys`;
/// `None` when no operation can change it. A key enters the list the first
/// time it is written (`pushKeyIfNew`) and leaves it when removed.
pub(crate) fn print_keys_update(def: &TransformDef<'_>, t: &CheckedTransform) -> R<Option<String>> {
    let Update::Map(ops) = &t.update else {
        return Err("a key list for a transform that is not a map transform");
    };
    let frame = TransformFrame { committed: def.committed.clone() };
    let env = def.env(&frame);
    let mut p = Printer::new(&env);
    let keys = format!("{COMMITTED}.{}_keys", t.member);
    let term = keys_after(&mut p, ops, keys)?;
    if p.lifted {
        return Err("a key that can fail");
    }
    Ok(term)
}

/// `acc` (the member map) after `ops`, in order. Consecutive writes to the same
/// nested map (`m[k].insert(..)` twice) share one read and write-back of that
/// map, as the source chain `m[k].insert(..).update(..)` reads it once. Keys
/// read the entry state, never the map being built, so equal printed keys
/// name the same place in every write of the run.
fn map_ops(p: &mut Printer<'_, '_>, ops: &[Op], mut acc: String, fresh: &mut usize) -> R<String> {
    let mut i = 0;
    while i < ops.len() {
        let Some(place) = nested_write(&ops[i]) else {
            acc = map_op(p, &ops[i], acc, fresh)?;
            i += 1;
            continue;
        };
        let at = place_keys(p, place)?;
        let mut writes = vec![write_at_place(p, &ops[i])?];
        let mut j = i + 1;
        while let Some(next) = ops.get(j).and_then(nested_write) {
            if place_keys(p, next)? != at {
                break;
            }
            writes.push(write_at_place(p, &ops[j])?);
            j += 1;
        }
        acc = at_place(place, p, acc, fresh, &|cur| {
            writes.iter().fold(cur.to_string(), |m, w| w.apply(&m))
        })?;
        i = j;
    }
    Ok(acc)
}

/// The place of a write into a nested map (`m[k]`, not the member itself).
fn nested_write(op: &Op) -> Option<&Place<TExpr>> {
    match op {
        StorageOp::MapInsert(place, ..)
        | StorageOp::MapUpdate(place, ..)
        | StorageOp::MapRemove(place, _)
        | StorageOp::MapClear(place)
            if matches!(place, Place::Index(..)) =>
        {
            Some(place)
        }
        _ => None,
    }
}

/// A place's member and keys, printed: equal for the same place.
fn place_keys(p: &mut Printer<'_, '_>, place: &Place<TExpr>) -> R<Vec<String>> {
    match place {
        Place::Member(m) => Ok(vec![m.clone()]),
        Place::Index(base, k) => {
            let mut out = place_keys(p, base)?;
            out.push(p.expr(k)?);
            Ok(out)
        }
    }
}

/// One write applied to the map at its place.
enum Write {
    Insert(String, String),
    Remove(String),
    Clear,
}

impl Write {
    fn apply(&self, cur: &str) -> String {
        match self {
            Write::Insert(k, v) => format!("(Cambrian.AddressMap.insert {cur} {k} {v})"),
            Write::Remove(k) => format!("(Cambrian.AddressMap.remove {cur} {k})"),
            Write::Clear => "Cambrian.AddressMap.empty".into(),
        }
    }
}

fn write_at_place(p: &mut Printer<'_, '_>, op: &Op) -> R<Write> {
    Ok(match op {
        StorageOp::MapInsert(_, k, v) | StorageOp::MapUpdate(_, k, v) => Write::Insert(p.expr(k)?, p.expr(v)?),
        StorageOp::MapRemove(_, k) => Write::Remove(p.expr(k)?),
        StorageOp::MapClear(_) => Write::Clear,
        _ => unreachable!("only writes reach here"),
    })
}

fn map_op(p: &mut Printer<'_, '_>, op: &Op, acc: String, fresh: &mut usize) -> R<String> {
    Ok(match op {
        StorageOp::MapInsert(place, k, v) | StorageOp::MapUpdate(place, k, v) => {
            let (k, v) = (p.expr(k)?, p.expr(v)?);
            at_place(place, p, acc, fresh, &|cur| format!("(Cambrian.AddressMap.insert {cur} {k} {v})"))?
        }
        StorageOp::MapRemove(place, k) => {
            let k = p.expr(k)?;
            at_place(place, p, acc, fresh, &|cur| format!("(Cambrian.AddressMap.remove {cur} {k})"))?
        }
        StorageOp::MapClear(place) => at_place(place, p, acc, fresh, &|_| "Cambrian.AddressMap.empty".into())?,
        // The inner operations already act on `map[key]`.
        StorageOp::Entry(_, _, inner) => map_ops(p, inner, acc, fresh)?,
        StorageOp::Let(b, v, inner) => {
            // A failing body runs in its own `do`, after the binder: `←` must
            // not lift above the `let` it reads. A failing value alone lifts
            // as before.
            let mut vp = Printer::new(p.env);
            let v = vp.expr(v)?;
            let b = p.env.binder(b);
            let mut bp = Printer::new(p.env);
            let body = map_ops(&mut bp, inner, acc, fresh)?;
            if bp.lifted {
                p.lift(format!("(do let {b} := {v}; pure {body})"))
            } else {
                p.lifted |= vp.lifted;
                format!("(let {b} := {v}\n{body})")
            }
        }
        StorageOp::If(c, then_ops, else_ops) => {
            let c = p.expr(c)?;
            // Each branch fails inside its own `do`, so only the selected
            // branch runs its failing operations.
            let mut tp = Printer::new(p.env);
            let t = map_ops(&mut tp, then_ops, acc.clone(), fresh)?;
            let mut fp = Printer::new(p.env);
            let f = match else_ops {
                Some(ops) => map_ops(&mut fp, ops, acc.clone(), fresh)?,
                None => acc,
            };
            if tp.lifted || fp.lifted {
                let t = if tp.lifted { format!("(do pure {t})") } else { format!("(pure {t})") };
                let f = if fp.lifted { format!("(do pure {f})") } else { format!("(pure {f})") };
                p.lift(format!("if {c} then {t} else {f}"))
            } else {
                format!("(if {c} then {t} else {f})")
            }
        }
        StorageOp::Alias(..) => return Err("an alias the checker did not splice"),
    })
}

/// `acc` with the map at `place` replaced by `f` of it. A nested place reads
/// its map from the enclosing one (`lookup … |>.get!`, the empty map when the
/// key is absent) and writes it back; each enclosing map is bound once.
fn at_place(
    place: &Place<TExpr>,
    p: &mut Printer<'_, '_>,
    acc: String,
    fresh: &mut usize,
    f: &dyn Fn(&str) -> String,
) -> R<String> {
    match place {
        Place::Member(_) => Ok(f(&acc)),
        Place::Index(base, k) => {
            let k = p.expr(k)?;
            let outer = format!("__cam_m{}", *fresh);
            *fresh += 1;
            let inner = format!("(Cambrian.AddressMap.lookup {outer} {k} |>.get!)");
            let updated = f(&inner);
            let write = format!("(Cambrian.AddressMap.insert {outer} {k} {updated})");
            at_place(base, p, acc, fresh, &|cur| format!("(let {outer} := {cur}\n{write})"))
        }
    }
}

/// The key list after `ops`; `None` when none of them can change it.
fn keys_after(p: &mut Printer<'_, '_>, ops: &[Op], mut term: String) -> R<Option<String>> {
    let mut changed = false;
    for op in ops {
        if let Some(next) = keys_after_op(p, op, &term)? {
            term = next;
            changed = true;
        }
    }
    Ok(changed.then_some(term))
}

fn keys_after_op(p: &mut Printer<'_, '_>, op: &Op, term: &str) -> R<Option<String>> {
    Ok(match op {
        StorageOp::MapInsert(place, k, _) | StorageOp::MapUpdate(place, k, _) | StorageOp::Entry(place, k, _) => {
            let key = match place {
                Place::Member(_) => k,
                nested => first_key(nested),
            };
            Some(format!("(Cambrian.AddressMap.pushKeyIfNew {term} {})", p.expr(key)?))
        }
        StorageOp::MapRemove(Place::Member(_), k) => {
            Some(format!("(Cambrian.AddressMap.removeKey {term} {})", p.expr(k)?))
        }
        StorageOp::MapClear(Place::Member(_)) => Some("[]".to_string()),
        // Removing or clearing below the first level keeps the outer key.
        StorageOp::MapRemove(..) | StorageOp::MapClear(_) => None,
        StorageOp::If(c, then_ops, else_ops) => {
            let t = keys_after(p, then_ops, term.to_string())?;
            let f = match else_ops {
                Some(ops) => keys_after(p, ops, term.to_string())?,
                None => None,
            };
            if t.is_none() && f.is_none() {
                return Ok(None);
            }
            let c = p.expr(c)?;
            Some(format!(
                "(if {c} then {} else {})",
                t.unwrap_or_else(|| term.to_string()),
                f.unwrap_or_else(|| term.to_string())
            ))
        }
        StorageOp::Let(b, v, inner) => match keys_after(p, inner, term.to_string())? {
            Some(inner) => {
                let v = p.expr(v)?;
                Some(format!("(let {} := {v}\n{inner})", p.env.binder(b)))
            }
            None => None,
        },
        StorageOp::Alias(..) => return Err("an alias the checker did not splice"),
    })
}

/// The member-level key a nested place writes under (`m[k1][k2]` → `k1`).
fn first_key(place: &Place<TExpr>) -> &TExpr {
    match place {
        Place::Index(base, k) if matches!(**base, Place::Member(_)) => k,
        Place::Index(base, _) => first_key(base),
        Place::Member(_) => unreachable!("a member place has no key"),
    }
}
