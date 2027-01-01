// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! Lean P4c — detect HashMap members that need a parallel `_keys` ghost field.

use crate::ast::{Entity, Expr, ExprKind, Member, RouteAction};

fn action_walks_any(action: &RouteAction, walk: &dyn Fn(&Expr) -> bool) -> bool {
    crate::analysis::action_walks_any(action, walk)
}

fn entity_walks_any<F: Fn(&Expr) -> bool>(entity: &Entity, walk: F) -> bool {
    for route in &entity.routes {
        for action in route.body.all_actions() {
            if action_walks_any(action, &walk) {
                return true;
            }
        }
        for wc in &route.where_clauses {
            if walk(&wc.condition) {
                return true;
            }
        }
        for fc in &route.from_clauses {
            for arg in &fc.args {
                if walk(arg) {
                    return true;
                }
            }
        }
    }
    for member in &entity.members {
        if let Some(default) = &member.default_value {
            if walk(default) {
                return true;
            }
        }
        for transform in &member.transforms {
            if walk(&transform.body) {
                return true;
            }
        }
    }
    false
}

/// Whether `expr` iterates the map `is_member` recognises (`.keys()` /
/// `.values()` / `.iter()`, `.len()` / `.is_empty()`, a chain or `for` over it).
fn is_iter_method(name: &str) -> bool {
    matches!(name, "keys" | "values" | "iter")
}

fn is_chain_method(name: &str) -> bool {
    matches!(
        name,
        "fold" | "collect" | "filter" | "map" | "take" | "enumerate" | "len"
    )
}

fn member_walk(expr: &Expr, is_member: &dyn Fn(&Expr) -> bool) -> bool {
    match &expr.kind {
        ExprKind::MethodCall(base, method, args) => {
            if (method == "is_empty" || method == "len") && args.is_empty() {
                if is_member(base) {
                    return true;
                }
            }
            if (is_iter_method(method) && args.is_empty()) || is_chain_method(method) {
                if is_member(base) {
                    return true;
                }
            }
            member_walk(base, is_member) || args.iter().any(|a| member_walk(a, is_member))
        }
        ExprKind::For(_, it, body) => {
            is_member(it)
                || member_walk(it, is_member)
                || member_walk(body, is_member)
        }
        ExprKind::BinOp(l, _, r) | ExprKind::Index(l, r) => {
            member_walk(l, is_member) || member_walk(r, is_member)
        }
        ExprKind::UnaryOp(_, e) | ExprKind::FieldAccess(e, _) | ExprKind::Cast(e, _) | ExprKind::Some(e) => {
            member_walk(e, is_member)
        }
        ExprKind::If(c, t, e) => {
            member_walk(c, is_member)
                || member_walk(t, is_member)
                || e.as_ref().map_or(false, |x| member_walk(x, is_member))
        }
        ExprKind::Let(_, v, b) => member_walk(v, is_member) || member_walk(b, is_member),
        ExprKind::Block(items) => items.iter().any(|e| member_walk(e, is_member)),
        ExprKind::RecordConstruct(_, fields) | ExprKind::RecordUpdate(_, fields) => {
            fields.iter().any(|(_, e)| member_walk(e, is_member))
        }
        ExprKind::Closure(_, b) => member_walk(b, is_member),
        ExprKind::Tuple(es) => es.iter().any(|e| member_walk(e, is_member)),
        ExprKind::Match(s, arms) => {
            member_walk(s, is_member) || arms.iter().any(|a| member_walk(&a.body, is_member))
        }
        ExprKind::EnumVariantWithData(_, _, args) => args.iter().any(|a| member_walk(a, is_member)),
        ExprKind::FnCall(_, args) | ExprKind::MacroRef(_, args) => {
            args.iter().any(|a| member_walk(a, is_member))
        }
        ExprKind::Range(s, e) => member_walk(s, is_member) || member_walk(e, is_member),
        ExprKind::NamespacedCall { args, .. } => args.iter().any(|a| member_walk(a, is_member)),
        ExprKind::AddressOf {
            args, with_params, ..
        } => {
            args.iter().any(|a| member_walk(a, is_member))
                || with_params.iter().any(|(_, e)| member_walk(e, is_member))
        }
        ExprKind::Encode { value, .. } => member_walk(value, is_member),
        _ => false,
    }
}

/// True when the entity iterates `member_name` via `.keys()` / `.values()` /
/// `.iter()`, `for pat in m`, or iterator chains rooted at the member, or an
/// invariant of the program being emitted iterates it (see
/// [`set_spec_iterated_maps`]).
pub fn member_needs_keys_list(entity: &Entity, member_name: &str) -> bool {
    let named = |e: &Expr| matches!(&e.kind, ExprKind::Ident(n) if n == member_name);
    let mut route_for = false;
    for route in &entity.routes {
        crate::analysis::walk::for_each_route_action(&route.body, |a| {
            if let RouteAction::For { iter, .. } = a {
                route_for |= matches!(&iter.kind, ExprKind::Ident(n) if n == member_name);
            }
        });
    }
    route_for
        || entity_walks_any(entity, |e| member_walk(e, &named))
        || SPEC_ITERATED.with(|s| s.borrow().contains(&(entity.name.clone(), member_name.to_owned())))
}

thread_local! {
    /// `(entity, map member)` pairs an invariant of the program being emitted
    /// iterates (`m.keys()`, a fold over `inst.m`, ...): those maps keep a key
    /// list in the Lean state too, which the check reads.
    static SPEC_ITERATED: std::cell::RefCell<std::collections::HashSet<(String, String)>> =
        std::cell::RefCell::new(std::collections::HashSet::new());
}

/// Seed [`member_needs_keys_list`]'s invariant half for `program` (`None`
/// clears it). Called where Lean emission and Lean validation start.
pub fn set_spec_iterated_maps(program: Option<&crate::ast::Program>) {
    let mut out = std::collections::HashSet::new();
    if let Some(program) = program {
        for iv in &program.invariants {
            let single = iv.instances.len() == 1;
            let exprs: Vec<&Expr> = iv
                .checks
                .iter()
                .chain(iv.track.iter().map(|b| &b.value))
                .chain(iv.derived.iter().map(|q| &q.return_value))
                .collect();
            for inst in &iv.instances {
                let Some(entity) = program.entities.iter().find(|e| e.name == inst.entity) else { continue };
                for m in entity.members.iter().filter(|m| member_is_hashmap(m)) {
                    let is_member = |e: &Expr| match &e.kind {
                        ExprKind::Ident(n) => single && *n == m.name,
                        ExprKind::FieldAccess(base, f) => {
                            *f == m.name && matches!(&base.kind, ExprKind::Ident(i) if *i == inst.name)
                        }
                        _ => false,
                    };
                    if exprs.iter().any(|e| member_walk(e, &is_member)) {
                        out.insert((entity.name.clone(), m.name.clone()));
                    }
                }
            }
        }
    }
    SPEC_ITERATED.with(|s| *s.borrow_mut() = out);
}

pub fn hashmap_members_needing_keys(entity: &Entity) -> std::collections::HashSet<String> {
    let mut out = std::collections::HashSet::new();
    for m in &entity.members {
        if matches!(&m.ty, crate::ast::Type::Generic(name, p) if name == "HashMap" && p.len() == 2)
            && member_needs_keys_list(entity, &m.name)
        {
            out.insert(m.name.clone());
        }
    }
    out
}

pub fn member_is_hashmap(member: &Member) -> bool {
    matches!(&member.ty, crate::ast::Type::Generic(name, p) if name == "HashMap" && p.len() == 2)
}
