// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! Lean P4c — `HashMap<K,V>` expression and member-transform lowering.

use crate::ast::{Entity, Expr, ExprKind, Member, Pattern, Type};
use crate::ir::place::{lower_map_transform, StorageOp};

use super::super::expr::{gen_expr, LeanExprCtx};
use super::map_analysis::{member_is_hashmap, member_needs_keys_list};

pub fn map_member_name(expr: &Expr) -> Option<String> {
    match &expr.kind {
        ExprKind::Ident(name) => Some(name.clone()),
        ExprKind::MethodCall(base, _, _) | ExprKind::Index(base, _) => map_member_name(base),
        _ => None,
    }
}

/// True when `name` resolves to a `HashMap`-typed binding in the
/// current context — either an entity state member, or a route /
/// pure-fn parameter / `let` whose type the caller marked as map.
pub(super) fn ident_is_hashmap(name: &str, ctx: &LeanExprCtx<'_>) -> bool {
    if ctx
        .entity
        .members
        .iter()
        .any(|m| m.name == name && member_is_hashmap(m))
    {
        return true;
    }
    ctx.hashmap_idents.contains(name)
}

/// A lookup selects a different map, whose keys are not the root member's keys.
/// Only map-preserving method chains retain the top-level member identity.
fn direct_map_member(expr: &Expr) -> Option<&str> {
    match &expr.kind {
        ExprKind::Ident(name) => Some(name),
        ExprKind::MethodCall(base, method, _)
            if matches!(method.as_str(), "insert" | "update" | "remove") =>
        {
            direct_map_member(base)
        }
        _ => None,
    }
}

fn member_keys_access(member: &str, ctx: &LeanExprCtx<'_>) -> String {
    format!("{}.{}_keys", ctx.state_var, member)
}

/// Lower `EmptyCollection` / `{}` for a known HashMap member context.
pub fn gen_empty_map() -> String {
    "Cambrian.AddressMap.empty".to_string()
}

/// Try to lower `m[k]` when base is a HashMap member or map-typed ident.
pub fn try_gen_map_index(base: &Expr, idx: &Expr, ctx: &LeanExprCtx<'_>) -> Option<String> {
    let program = ctx.type_ctx.program;
    let map_result = match &base.kind {
        ExprKind::FnCall(f, _) => program.pure_fns.iter().find(|p| p.name == *f),
        ExprKind::EnumVariantWithData(lib, f, _) => program
            .libraries
            .iter()
            .find(|l| l.name == *lib)
            .and_then(|l| l.pure_fns.iter().find(|p| p.name == *f)),
        _ => None,
    }
    .is_some_and(|p| matches!(&p.return_type, Type::Generic(g, _) if g == "HashMap"));
    if map_result {
        return Some(format!(
            "(Cambrian.AddressMap.lookup ({}) {} |>.get!)",
            gen_expr(base, ctx),
            gen_expr(idx, ctx)
        ));
    }
    let name = match &base.kind {
        ExprKind::TemporalRef(name) => name.clone(),
        _ => map_member_name(base)?,
    };
    if !ident_is_hashmap(&name, ctx) {
        return None;
    }
    let map = gen_expr(base, ctx);
    let k = gen_expr(idx, ctx);
    Some(format!(
        "(Cambrian.AddressMap.lookup {} {} |>.get!)",
        map, k
    ))
}

/// Lower `.insert` / `.update` / `.remove` / membership / keys on a map receiver.
pub fn try_gen_map_method_call(
    base: &Expr,
    method: &str,
    args: &[Expr],
    ctx: &LeanExprCtx<'_>,
) -> Option<String> {
    let mut is_state_member = false;
    let map = match &base.kind {
        // Chained `{}.insert(k, v)` / `{}.update(...)` shapes in map
        // member transforms: the receiver is a literal empty map.
        ExprKind::EmptyCollection => "Cambrian.AddressMap.empty".to_string(),
        // Chained `m.update(k1, v1).update(k2, v2)` shapes: the inner
        // method-call also returns a map, so we recurse and use its
        // lowered term as the receiver of the outer call. Without
        // this branch, only the *last* `.update(...)` in a chain
        // survives the lowering — earlier updates get silently
        // dropped, which corrupts every transfer/burn/delegate that
        // touches two map entries.
        ExprKind::MethodCall(inner_base, inner_method, inner_args) => {
            if let Some(inner_term) =
                try_gen_map_method_call(inner_base, inner_method, inner_args, ctx)
            {
                let name = direct_map_member(base).unwrap_or_default();
                is_state_member = ctx
                    .entity
                    .members
                    .iter()
                    .any(|m| m.name == name && member_is_hashmap(m));
                format!("({})", inner_term)
            } else {
                return None;
            }
        }
        _ => {
            let name = map_member_name(base)?;
            if !ident_is_hashmap(&name, ctx) {
                return None;
            }
            // Classify by the root, but lower the complete receiver. Replacing
            // an indexed receiver by its root loses the selected inner map.
            is_state_member = ctx
                .entity
                .members
                .iter()
                .any(|m| Some(m.name.as_str()) == direct_map_member(base) && member_is_hashmap(m));
            gen_expr(base, ctx)
        }
    };
    // Bind a name to thread the existing `member_needs_keys_list`
    // lookup path below.
    let name = map_member_name(base).unwrap_or_default();
    match method {
        "insert" | "update" if args.len() == 2 => {
            let k = gen_expr(&args[0], ctx);
            let v = gen_expr(&args[1], ctx);
            Some(format!("Cambrian.AddressMap.insert {} {} {}", map, k, v))
        }
        "remove" if args.len() == 1 => {
            let k = gen_expr(&args[0], ctx);
            Some(format!("Cambrian.AddressMap.remove {} {}", map, k))
        }
        "keys" if args.is_empty() => {
            if is_state_member && member_needs_keys_list(ctx.entity, &name) {
                Some(member_keys_access(&name, ctx))
            } else {
                Some(format!("Cambrian.AddressMap.keys {}", map))
            }
        }
        "values" if args.is_empty() => Some(format!("Cambrian.AddressMap.values {}", map)),
        "len" if args.is_empty() => {
            if is_state_member && member_needs_keys_list(ctx.entity, &name) {
                Some(format!("({}).length", member_keys_access(&name, ctx)))
            } else {
                Some(format!("Cambrian.AddressMap.length {}", map))
            }
        }
        "is_empty" if args.is_empty() => {
            if is_state_member && member_needs_keys_list(ctx.entity, &name) {
                Some(format!("({}).isEmpty", member_keys_access(&name, ctx)))
            } else {
                Some(format!("Cambrian.AddressMap.isEmpty {}", map))
            }
        }
        "exists" | "contains" if args.len() == 1 => {
            let k = gen_expr(&args[0], ctx);
            Some(format!("Cambrian.AddressMap.contains {} {}", map, k))
        }
        "collect" if args.is_empty() => {
            // Defer to inner — handled by lean_iter when chained.
            None
        }
        _ => None,
    }
}

/// After lowering a map transform body, produce optional `_keys` field update.
pub fn keys_update_for_transform_body(
    member: &Member,
    body: &Expr,
    ctx: &LeanExprCtx<'_>,
) -> Option<String> {
    if !member_needs_keys_list(ctx.entity, &member.name) {
        return None;
    }
    let keys = member_keys_access(&member.name, ctx);
    keys_update_term(member, body, ctx, &keys)
        .map(|term| format!("{}_keys := {}", member.name, term))
}

fn keys_update_term(
    member: &Member,
    body: &Expr,
    ctx: &LeanExprCtx<'_>,
    keys: &str,
) -> Option<String> {
    let in_constructor = true;
    let ops = lower_map_transform(&member.name, &ctx.entity.members, body, in_constructor)
        .unwrap_or_else(|e| panic!("L15 admits only map transforms that lower; `{}`: {e:?}", member.name));
    keys_after(&ops, ctx, keys.to_string(), keys)
}

/// The member's key list after `ops`, starting from `term`; `None` when the
/// ops leave it unchanged.
fn keys_after(ops: &[StorageOp<&Expr>], ctx: &LeanExprCtx<'_>, mut term: String, keys: &str) -> Option<String> {
    let mut changed = false;
    for op in ops {
        if let Some(next) = keys_after_op(op, ctx, &term, keys) {
            term = next;
            changed = true;
        }
    }
    changed.then_some(term)
}

fn keys_after_op(op: &StorageOp<&Expr>, ctx: &LeanExprCtx<'_>, term: &str, keys: &str) -> Option<String> {
    let operand = |term: &str| if term == keys { term.to_string() } else { format!("({term})") };
    match op {
        StorageOp::MapInsert(_, k, _) | StorageOp::MapUpdate(_, k, _) | StorageOp::Entry(_, k, _) => {
            Some(format!("Cambrian.AddressMap.pushKeyIfNew ({}) {}", term, gen_expr(k, ctx)))
        }
        StorageOp::MapRemove(_, k) => {
            Some(format!("Cambrian.AddressMap.removeKey {} {}", operand(term), gen_expr(k, ctx)))
        }
        StorageOp::MapClear(_) => Some("[]".to_string()),
        StorageOp::If(cond, then_ops, else_ops) => {
            let then_term = keys_after(then_ops, ctx, term.to_string(), keys);
            let else_term = else_ops.as_ref().and_then(|ops| keys_after(ops, ctx, term.to_string(), keys));
            if then_term.is_none() && else_term.is_none() {
                return None;
            }
            Some(format!(
                "if {} then {} else {}",
                gen_expr(cond, ctx),
                then_term.unwrap_or_else(|| term.to_string()),
                else_term.unwrap_or_else(|| term.to_string()),
            ))
        }
        StorageOp::Alias(name, value, inner) => {
            let inner_term = keys_after(inner, ctx, term.to_string(), keys)?;
            Some(bind_if_used(&Pattern::Ident(name.clone()), value, inner, inner_term, ctx))
        }
        StorageOp::Let(pattern, value, inner) => {
            let inner_term = keys_after(inner, ctx, term.to_string(), keys)?;
            Some(bind_if_used(pattern, value, inner, inner_term, ctx))
        }
    }
}

/// `term` under `let pattern := value` when a key or condition of `inner`
/// mentions a name the pattern binds.
fn bind_if_used(
    pattern: &Pattern,
    value: &Expr,
    inner: &[StorageOp<&Expr>],
    term: String,
    ctx: &LeanExprCtx<'_>,
) -> String {
    let mut names = Vec::new();
    pattern_names(pattern, &mut names);
    let mut used = false;
    for op in inner {
        op.walk(&mut |op| {
            let read: Vec<&Expr> = match op {
                StorageOp::MapInsert(_, k, _)
                | StorageOp::MapUpdate(_, k, _)
                | StorageOp::Entry(_, k, _)
                | StorageOp::MapRemove(_, k) => vec![k],
                StorageOp::If(cond, ..) => vec![cond],
                StorageOp::Alias(_, value, _) | StorageOp::Let(_, value, _) => vec![value],
                StorageOp::MapClear(_) => Vec::new(),
            };
            used |= read.iter().any(|e| names.iter().any(|n| crate::ast::expr_mentions_ident(e, n)));
        });
    }
    if !used {
        return term;
    }
    const HOLE: &str = "__cam_keys_term__";
    let binding = Expr::new(ExprKind::Let(
        pattern.clone(),
        Box::new(value.clone()),
        Box::new(Expr::new(ExprKind::Ident(HOLE.to_string()))),
    ));
    gen_expr(&binding, ctx).replace(HOLE, &format!("({term})"))
}

fn pattern_names(pattern: &Pattern, out: &mut Vec<String>) {
    match pattern {
        Pattern::Ident(name) => out.push(name.clone()),
        Pattern::Tuple(items) => items.iter().for_each(|p| pattern_names(p, out)),
        Pattern::Deref(p) | Pattern::Some(p) => pattern_names(p, out),
        _ => {}
    }
}

/// Build `{ s with m := …, m_keys := … }` fields for one HashMap member transform.
pub fn hashmap_transform_fields(
    entity: &Entity,
    member: &Member,
    route_name: &str,
    phase: Option<&str>,
    route_args: &str,
    body: &Expr,
    ctx: &LeanExprCtx<'_>,
) -> Vec<String> {
    let phase_suffix = phase.map(|p| format!("_{}", p)).unwrap_or_default();
    let map_val = format!(
        "{} := {}.Members.M_{}.{}{} {} ctx{} inst{}",
        member.name,
        entity.name,
        member.name,
        route_name,
        phase_suffix,
        ctx.state_var,
        if ctx.type_ctx.use_predictable_profile { "" } else { " w.block" },
        route_args,
    );
    let mut fields = vec![map_val];
    // The default profile prints the key list from the checked IR (P11b-6f).
    if !ctx.type_ctx.use_predictable_profile {
        return fields;
    }
    if let Some(keys_field) = keys_update_for_transform_body(member, body, ctx) {
        fields.push(keys_field);
    }
    fields
}
