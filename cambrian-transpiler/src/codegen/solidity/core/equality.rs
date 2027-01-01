// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! Structural `==` / `!=` for values Solidity cannot compare with its
//! built-in operator: `string`, `bytes`, arrays, `Option_*` structs,
//! records and payload enums. Compound types compare through one
//! generated `_cam_eq_<T>(a, b)` helper per type, so each operand is
//! evaluated once; a payload enum compares its tag first and then only the
//! slots of that variant.

use super::ctx::EvmCtx;
use super::option::{option_struct_name, strip_memory_ty};
use super::scratch::EmitScratch;
use super::state::{is_payload_enum, payload_enum_field_name};
use super::types::{is_own_sol_type, qualify_own, sol_type_entity, FILE_ALIAS};
use crate::ast::{Entity, EnumDecl, Program, Type};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};

fn base(sol_ty: &str) -> &str {
    let t = strip_memory_ty(sol_ty);
    t.strip_suffix(" calldata").unwrap_or(t)
}

/// `Entity.T`, a type of another contract, as that entity's types and `T`;
/// a file-level type the contract hides as the program's; any other type as
/// `scope` and itself.
fn resolve<'a, 't>(t: &'t str, scope: Option<&'a Entity>, ctx: &'a EvmCtx) -> (Option<&'a Entity>, &'t str) {
    if let Some(bare) = t.strip_prefix(FILE_ALIAS) {
        return (Some(ctx.program_types()), bare);
    }
    match t.split_once('.') {
        Some((entity, bare)) => (ctx.entity_types(entity), bare),
        None => (scope, t),
    }
}

/// The enum `t` names in `scope`: the entity's own, else the program's.
fn enum_named<'a>(t: &str, scope: Option<&'a Entity>, ctx: &'a EvmCtx) -> Option<&'a EnumDecl> {
    scope.and_then(|s| s.enums.iter().find(|e| e.name == t)).or_else(|| ctx.enum_decls.get(t))
}

fn needs_helper(t: &str, scope: Option<&Entity>, ctx: &EvmCtx) -> bool {
    let (scope, t) = resolve(t, scope, ctx);
    if t.ends_with("[]") || scope.is_some_and(|s| s.records.iter().any(|r| r.name == t)) {
        return true;
    }
    // A declared enum comes before the prefix: `Option_Kind` can be one.
    match enum_named(t, scope, ctx) {
        Some(e) => is_payload_enum(e) || ctx.record_decls.contains_key(t),
        None => t.starts_with("Option_") || ctx.record_decls.contains_key(t),
    }
}

/// `sol_ty` (with or without a data location) has no built-in `==`.
pub(crate) fn is_structural(sol_ty: &str, scope: Option<&Entity>, ctx: &EvmCtx) -> bool {
    let t = base(sol_ty);
    t == "string" || t == "bytes" || needs_helper(t, scope, ctx)
}

fn helper_name(t: &str) -> String {
    format!("_cam_eq_{}", t.replace("[]", "_arr").replace('.', "__"))
}

/// `a == b` over values of Solidity type `sol_ty`. `owner` is the entity
/// whose contract scope the comparison is printed in, if any: helpers for
/// that entity's own records and enums are emitted inside its contract.
pub(crate) fn gen_eq(
    sol_ty: &str,
    a: &str,
    b: &str,
    owner: Option<&Entity>,
    ctx: &EvmCtx,
    scratch: &RefCell<EmitScratch>,
) -> String {
    let mut needed = Vec::new();
    let out = eq_expr(base(sol_ty), a, b, owner, ctx, &mut needed);
    let mut s = scratch.borrow_mut();
    for t in needed {
        match t.strip_prefix(FILE_ALIAS) {
            Some(bare) => s.record_eq_helper(None, bare.to_owned()),
            None => s.record_eq_helper(local_owner(&t, owner), t),
        }
    }
    out
}

/// The entity whose contract declares `t`, if it is `owner`.
fn local_owner(t: &str, owner: Option<&Entity>) -> Option<String> {
    owner.filter(|o| is_own_sol_type(o, t)).map(|o| o.name.clone())
}

fn eq_expr(t: &str, a: &str, b: &str, scope: Option<&Entity>, ctx: &EvmCtx, needed: &mut Vec<String>) -> String {
    match t {
        "string" => format!("(keccak256(bytes({a})) == keccak256(bytes({b})))"),
        "bytes" => format!("(keccak256({a}) == keccak256({b}))"),
        _ if needs_helper(t, scope, ctx) => {
            needed.push(t.to_owned());
            // A helper at file level, which one of the contract's may hide.
            match t.strip_prefix(FILE_ALIAS) {
                Some(bare) => format!("{FILE_ALIAS}{}({a}, {b})", helper_name(bare)),
                None => format!("{}({a}, {b})", helper_name(t)),
            }
        }
        _ => format!("({a} == {b})"),
    }
}

/// Option struct name → its payload's Solidity type.
fn option_payloads(program: &Program, ctx: &EvmCtx) -> BTreeMap<String, String> {
    super::option::collect_option_inners(program, ctx)
        .iter()
        .map(|inner| {
            (
                option_struct_name(inner),
                super::option::payload_sol_ty(inner),
            )
        })
        .collect()
}

/// Definitions of the helpers recorded for `owner` (`None`: file scope),
/// including the helpers they call. Helpers of other scopes they need are
/// recorded back into `scratch` for that scope.
pub(crate) fn gen_eq_helpers(
    program: &Program,
    owner: Option<&Entity>,
    ctx: &EvmCtx,
    scratch: &RefCell<EmitScratch>,
) -> String {
    let key = owner.map(|e| e.name.clone());
    let mut todo: Vec<String> = scratch
        .borrow_mut()
        .take_eq_helpers(&key)
        .into_iter()
        .collect();
    if todo.is_empty() {
        return String::new();
    }
    let payloads = option_payloads(program, ctx);
    let program_scope = super::library::synthetic_entity("program");
    let field_scope = owner.unwrap_or(&program_scope);
    let (indent, vis) = if owner.is_some() {
        ("    ", " internal")
    } else {
        ("", "")
    };
    let mut done = BTreeSet::new();
    let mut defs = BTreeMap::new();
    while let Some(t) = todo.pop() {
        if !done.insert(t.clone()) {
            continue;
        }
        let mut needed = Vec::new();
        let body = helper_body(&t, field_scope, &payloads, ctx, &mut needed);
        for n in needed {
            match local_owner(&n, owner) {
                o if o == key => todo.push(n),
                o => scratch.borrow_mut().record_eq_helper(o, n),
            }
        }
        let name = helper_name(&t);
        let mut def = format!(
            "{indent}function {name}({t} memory a, {t} memory b){vis} pure returns (bool) {{\n"
        );
        for line in body {
            def.push_str(&format!("{indent}    {line}\n"));
        }
        def.push_str(&format!("{indent}}}\n"));
        defs.insert(name, def);
    }
    let mut out: String = defs.into_values().collect::<Vec<_>>().join("\n");
    out.push('\n');
    out
}

/// File-scope definitions of the `_cam_eq_*` helpers for `types` and of the
/// file-scope helpers they call.
pub(crate) fn gen_file_eq_helper_defs(program: &Program, types: &BTreeSet<String>, ctx: &EvmCtx) -> String {
    let scratch = RefCell::new(EmitScratch::new());
    for t in types {
        scratch.borrow_mut().record_eq_helper(None, t.clone());
    }
    gen_eq_helpers(program, None, ctx, &scratch)
}

fn helper_body(
    t: &str,
    field_scope: &Entity,
    payloads: &BTreeMap<String, String>,
    ctx: &EvmCtx,
    needed: &mut Vec<String>,
) -> Vec<String> {
    if let Some(elem) = t.strip_suffix("[]") {
        let e = eq_expr(elem, "a[i]", "b[i]", Some(field_scope), ctx, needed);
        return vec![
            "if (a.length != b.length) return false;".into(),
            format!("for (uint256 i = 0; i < a.length; ++i) {{ if (!{e}) return false; }}"),
            "return true;".into(),
        ];
    }
    // The fields of another contract's type are named in that contract.
    let named = t;
    let qualifier = t.split_once('.').map(|(e, _)| format!("{e}.")).unwrap_or_default();
    let (scope, t) = resolve(t, Some(field_scope), ctx);
    let field_scope = scope.unwrap_or(field_scope);
    let field_ty = |ty: &Type| qualify_own(field_scope, &qualifier, sol_type_entity(field_scope, ty, false, ctx));
    let own = field_scope.records.iter().any(|r| r.name == t) || field_scope.enums.iter().any(|e| e.name == t);
    if let Some(payload) = payloads.get(t).filter(|_| !own) {
        let payload = qualify_own(field_scope, &qualifier, payload.clone());
        let e = eq_expr(&payload, "a.some_0", "b.some_0", Some(field_scope), ctx, needed);
        return vec![
            "if (a.tag != b.tag) return false;".into(),
            format!("if (a.tag == {named}_Tag.None) return true;"),
            format!("return {e};"),
        ];
    }
    if let Some(rec) = field_scope.records.iter().find(|r| r.name == t).or_else(|| ctx.record_decls.get(t)) {
        let parts: Vec<String> = rec
            .fields
            .iter()
            .map(|f| {
                let fty = field_ty(&f.ty);
                let n = super::types::sol_field_ident(&f.name);
                eq_expr(&fty, &format!("a.{n}"), &format!("b.{n}"), Some(field_scope), ctx, needed)
            })
            .collect();
        return vec![format!("return {};", conj(parts))];
    }
    let decl = enum_named(t, Some(field_scope), ctx)
        .unwrap_or_else(|| panic!("EVM equality: `{t}` is not a record, enum, option or array"));
    let mut lines = vec!["if (a.tag != b.tag) return false;".to_owned()];
    for v in decl.variants.iter().filter(|v| !v.fields.is_empty()) {
        let parts: Vec<String> = v
            .fields
            .iter()
            .enumerate()
            .map(|(i, fty)| {
                let f = payload_enum_field_name(decl, &v.name, i);
                eq_expr(
                    &field_ty(fty),
                    &format!("a.{f}"),
                    &format!("b.{f}"),
                    Some(field_scope),
                    ctx,
                    needed,
                )
            })
            .collect();
        lines.push(format!(
            "if (a.tag == {named}_Tag.{}) return {};",
            v.name,
            conj(parts)
        ));
    }
    lines.push("return true;".into());
    lines
}

fn conj(parts: Vec<String>) -> String {
    if parts.is_empty() {
        "true".into()
    } else {
        parts.join(" && ")
    }
}
