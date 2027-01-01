// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! EVM lowering for `Option<T>` — tagged-union struct, not a 0-sentinel.
//!
//! ```solidity
//! enum Option_uint64_Tag { None, Some }
//! struct Option_uint64 {
//!     Option_uint64_Tag tag;
//!     uint64 some_0;
//! }
//! ```
//!
//! `none` / `some(v)` construct the struct; `match` dispatches on `.tag`.
//! `some(0)` is distinct from `none` (PW3-O-001).

use std::collections::{BTreeMap, HashMap};

use crate::ast::{Entity, Expr, ExprKind, Pattern, Program, RouteAction, Type};
use crate::ir::checked::{CheckedSpecs, TExpr, TypedProgram};
use crate::ir::ty::{DeclarationScope, NominalTypeId, Ty};

use super::ctx::EvmCtx;

/// Solidity struct name for `Option<inner>` (`Option_uint64`, `Option_Option_uint64`, …).
pub(crate) fn option_struct_name(inner: &Type) -> String {
    format!("Option_{}", option_type_ident(inner))
}

pub(crate) fn option_tag_name(inner: &Type) -> String {
    format!("{}_Tag", option_struct_name(inner))
}

/// Identifier-safe spelling of `ty` used inside `Option_*` names.
pub(crate) fn option_type_ident(ty: &Type) -> String {
    match ty {
        Type::Generic(n, ps) if n == "Option" && ps.len() == 1 => {
            format!("Option_{}", option_type_ident(&ps[0]))
        }
        Type::Generic(n, ps) if n == "Vec" && ps.len() == 1 => {
            format!("{}_arr", option_type_ident(&ps[0]))
        }
        Type::Generic(n, ps) if n == "HashMap" && ps.len() == 2 => {
            format!(
                "Map_{}_{}",
                option_type_ident(&ps[0]),
                option_type_ident(&ps[1])
            )
        }
        Type::Simple(name) => match name.as_str() {
            "u8" => "uint8".to_string(),
            "u16" => "uint16".to_string(),
            "u32" => "uint32".to_string(),
            "u64" => "uint64".to_string(),
            "u128" => "uint128".to_string(),
            "usize" | "U256" => "uint256".to_string(),
            "i8" => "int8".to_string(),
            "i16" => "int16".to_string(),
            "i32" => "int32".to_string(),
            "i64" => "int64".to_string(),
            "i128" => "int128".to_string(),
            "i256" | "int256" | "I256" => "int256".to_string(),
            "bool" => "bool".to_string(),
            "String" => "string".to_string(),
            "CamData" | "bytes" => "bytes".to_string(),
            "address" => "address".to_string(),
            "pubkey" | "bytes32" => "bytes32".to_string(),
            other => other.to_string(),
        },
        Type::TypedAddress(_) => "address".to_string(),
        Type::Tuple(items) => {
            let parts: Vec<String> = items.iter().map(option_type_ident).collect();
            format!("Tup_{}", parts.join("_"))
        }
        Type::Generic(_, _) => "bytes".to_string(),
    }
}

pub(crate) fn strip_memory_ty(sol_ty: &str) -> &str {
    sol_ty
        .strip_suffix(" memory")
        .or_else(|| sol_ty.strip_suffix(" storage"))
        .unwrap_or(sol_ty)
}

pub(crate) fn option_tag_some_cond(subject: &str, struct_name: &str) -> String {
    format!("{subject}.tag == {struct_name}_Tag.Some")
}

pub(crate) fn option_tag_none_cond(subject: &str, struct_name: &str) -> String {
    format!("{subject}.tag == {struct_name}_Tag.None")
}

pub(crate) fn payload_sol_ty(inner: &Type) -> String {
    match inner {
        Type::Generic(n, ps) if n == "Option" && ps.len() == 1 => option_struct_name(&ps[0]),
        Type::Generic(n, ps) if n == "Vec" && ps.len() == 1 => {
            format!("{}[]", payload_sol_ty(&ps[0]))
        }
        _ => option_type_ident(inner),
    }
}

fn option_nesting_depth(inner: &Type) -> u32 {
    match inner {
        Type::Generic(n, ps) if n == "Option" && ps.len() == 1 => 1 + option_nesting_depth(&ps[0]),
        _ => 0,
    }
}

fn visit_ty(ty: &Type, out: &mut BTreeMap<String, Type>) {
    match ty {
        Type::Generic(n, ps) if n == "Option" && ps.len() == 1 => {
            visit_ty(&ps[0], out);
            out.insert(option_struct_name(&ps[0]), ps[0].clone());
        }
        Type::Generic(_, ps) => {
            for p in ps {
                visit_ty(p, out);
            }
        }
        Type::Tuple(items) => {
            for t in items {
                visit_ty(t, out);
            }
        }
        Type::Simple(_) | Type::TypedAddress(_) => {}
    }
}

fn infer_ty(expr: &Expr, entity: &Entity, ctx: &EvmCtx) -> Option<Type> {
    match &expr.kind {
        ExprKind::Ident(name) => entity
            .members
            .iter()
            .find(|m| m.name == *name)
            .map(|m| m.ty.clone())
            .or_else(|| {
                entity.routes.iter().find_map(|r| {
                    r.params
                        .iter()
                        .find(|p| p.name == *name)
                        .map(|p| p.ty.clone())
                })
            }),
        ExprKind::IntLiteral(_) => {
            Some(Type::Simple("u64".into()))
        }
        ExprKind::BoolLiteral(_) => Some(Type::Simple("bool".into())),
        ExprKind::If(_, then, _) => infer_ty(then, entity, ctx),
        ExprKind::Some(inner) => infer_ty(inner, entity, ctx)
            .map(|t| Type::Generic("Option".into(), vec![t])),
        ExprKind::FieldAccess(base, field) => {
            let base_ty = infer_ty(base, entity, ctx)?;
            let rec_name = match &base_ty {
                Type::Simple(n) => n.clone(),
                Type::Generic(g, ps) if (g == "HashMap" || g == "Vec") && !ps.is_empty() => {
                    match ps.last()? {
                        Type::Simple(n) => n.clone(),
                        _ => return None,
                    }
                }
                _ => return None,
            };
            let rec = entity
                .records
                .iter()
                .find(|r| r.name == rec_name)
                .or_else(|| ctx.lookup_record(&rec_name))?;
            rec.fields
                .iter()
                .find(|f| f.name == *field)
                .map(|f| f.ty.clone())
        }
        ExprKind::Index(base, _) => {
            if let ExprKind::Ident(name) = &base.as_ref().kind {
                if let Some(member) = entity.members.iter().find(|m| m.name == *name) {
                    if let Type::Generic(g, ps) = &member.ty {
                        if g == "HashMap" && ps.len() == 2 {
                            return Some(ps[1].clone());
                        }
                        if g == "Vec" && ps.len() == 1 {
                            return Some(ps[0].clone());
                        }
                    }
                }
            }
            match infer_ty(base, entity, ctx)? {
                Type::Generic(g, ps) if (g == "HashMap" || g == "Vec") && !ps.is_empty() => {
                    ps.last().cloned()
                }
                _ => None,
            }
        }
        _ => None,
    }
}

fn walk_expr(expr: &Expr, entity: &Entity, ctx: &EvmCtx, out: &mut BTreeMap<String, Type>) {
    walk_expr_bindings(expr, entity, ctx, out, &mut HashMap::new());
}

fn walk_expr_bindings(
    expr: &Expr,
    entity: &Entity,
    ctx: &EvmCtx,
    out: &mut BTreeMap<String, Type>,
    bindings: &mut HashMap<String, Type>,
) {
    match &expr.kind {
        ExprKind::Some(inner) => {
            // A local binding (a `let`, a macro or pure-fn parameter) shadows
            // a route parameter of the same name.
            let inner_ty = match &inner.as_ref().kind {
                ExprKind::Ident(name) => bindings.get(name).cloned(),
                _ => None,
            }
            .or_else(|| infer_ty(inner, entity, ctx));
            if let Some(ty) = inner_ty {
                visit_ty(&Type::Generic("Option".into(), vec![ty]), out);
            }
            walk_expr_bindings(inner, entity, ctx, out, bindings);
        }
        ExprKind::BinOp(l, _, r) | ExprKind::Index(l, r) | ExprKind::Range(l, r) => {
            walk_expr_bindings(l, entity, ctx, out, bindings);
            walk_expr_bindings(r, entity, ctx, out, bindings);
        }
        ExprKind::UnaryOp(_, e) | ExprKind::FieldAccess(e, _) | ExprKind::Closure(_, e) => {
            walk_expr_bindings(e, entity, ctx, out, bindings)
        }
        ExprKind::For(_, iter, body) => {
            walk_expr_bindings(iter, entity, ctx, out, bindings);
            walk_expr_bindings(body, entity, ctx, out, bindings);
        }
        ExprKind::Cast(e, ty) => {
            walk_expr_bindings(e, entity, ctx, out, bindings);
            visit_ty(ty, out);
        }
        ExprKind::If(c, t, e) => {
            walk_expr_bindings(c, entity, ctx, out, bindings);
            walk_expr_bindings(t, entity, ctx, out, bindings);
            if let Some(e) = e {
                walk_expr_bindings(e, entity, ctx, out, bindings);
            }
        }
        ExprKind::Match(s, arms) => {
            walk_expr_bindings(s, entity, ctx, out, bindings);
            for a in arms {
                walk_expr_bindings(&a.body, entity, ctx, out, bindings);
            }
        }
        ExprKind::Let(Pattern::Ident(name), v, b) => {
            walk_expr_bindings(v, entity, ctx, out, bindings);
            let ty = infer_ty(v, entity, ctx).or_else(|| {
                if let ExprKind::Index(base, _) = &v.as_ref().kind {
                    if let ExprKind::Ident(inner) = &base.as_ref().kind {
                        return bindings.get(inner).and_then(|t| match t {
                            Type::Generic(g, ps) if g == "HashMap" && ps.len() == 2 => {
                                Some(ps[1].clone())
                            }
                            _ => None,
                        });
                    }
                }
                None
            });
            if let Some(ty) = ty {
                bindings.insert(name.clone(), ty);
            }
            walk_expr_bindings(b, entity, ctx, out, bindings);
            bindings.remove(name);
        }
        ExprKind::Let(_, v, b) => {
            walk_expr_bindings(v, entity, ctx, out, bindings);
            walk_expr_bindings(b, entity, ctx, out, bindings);
        }
        ExprKind::Block(items) => {
            let mut local: Vec<String> = Vec::new();
            for item in items {
                if let ExprKind::Let(Pattern::Ident(name), v, _) = &item.kind {
                    walk_expr_bindings(v, entity, ctx, out, bindings);
                    let ty = infer_ty(v, entity, ctx).or_else(|| {
                        if let ExprKind::Index(base, _) = &v.as_ref().kind {
                            if let ExprKind::Ident(inner) = &base.as_ref().kind {
                                return bindings.get(inner).and_then(|t| match t {
                                    Type::Generic(g, ps) if g == "HashMap" && ps.len() == 2 => {
                                        Some(ps[1].clone())
                                    }
                                    _ => None,
                                });
                            }
                        }
                        None
                    });
                    if let Some(ty) = ty {
                        bindings.insert(name.clone(), ty);
                        local.push(name.clone());
                    }
                }
                let target = match &item.kind {
                    ExprKind::Let(_, _, body) => body.as_ref(),
                    _ => item,
                };
                walk_expr_bindings(target, entity, ctx, out, bindings);
            }
            for name in local {
                bindings.remove(&name);
            }
        }
        ExprKind::ArrayLit(items) | ExprKind::Tuple(items) => {
            for e in items {
                walk_expr_bindings(e, entity, ctx, out, bindings);
            }
        }
        ExprKind::FnCall(_, args) | ExprKind::EnumVariantWithData(_, _, args) | ExprKind::MacroRef(_, args) => {
            for a in args {
                walk_expr_bindings(a, entity, ctx, out, bindings);
            }
        }
        ExprKind::MethodCall(recv, _, args) => {
            walk_expr_bindings(recv, entity, ctx, out, bindings);
            // A closure over a `Vec` binding's elements (`value.map(|x| ..)`)
            // sees its parameter at the element type.
            let elem = match &recv.as_ref().kind {
                ExprKind::Ident(name) => bindings.get(name).cloned(),
                _ => None,
            }
            .and_then(|t| match t {
                Type::Generic(g, ps) if g == "Vec" && ps.len() == 1 => Some(ps[0].clone()),
                _ => None,
            });
            for a in args {
                match (&a.kind, &elem) {
                    (ExprKind::Closure(pats, body), Some(t)) if pats.len() == 1 => {
                        if let Pattern::Ident(x) = &pats[0] {
                            let saved = bindings.insert(x.clone(), t.clone());
                            walk_expr_bindings(body, entity, ctx, out, bindings);
                            match saved {
                                Some(prev) => bindings.insert(x.clone(), prev),
                                None => bindings.remove(x),
                            };
                            continue;
                        }
                        walk_expr_bindings(a, entity, ctx, out, bindings);
                    }
                    _ => walk_expr_bindings(a, entity, ctx, out, bindings),
                }
            }
        }
        ExprKind::NamespacedCall { args, .. } => {
            for a in args {
                walk_expr_bindings(a, entity, ctx, out, bindings);
            }
        }
        ExprKind::RecordConstruct(_, fields) | ExprKind::RecordUpdate(_, fields) => {
            if let ExprKind::RecordUpdate(base, _) = &expr.kind {
                walk_expr_bindings(base, entity, ctx, out, bindings);
            }
            for (_, e) in fields {
                walk_expr_bindings(e, entity, ctx, out, bindings);
            }
        }
        _ => {}
    }
}

fn walk_action(a: &RouteAction, entity: &Entity, ctx: &EvmCtx, out: &mut BTreeMap<String, Type>) {
        match a {
            RouteAction::Send {
                args,
                dest,
                send_options,
                ..
            }
            | RouteAction::VarCall {
                args,
                dest,
                send_options,
                ..
            } => {
                for e in args {
                    walk_expr(e, entity, ctx, out);
                }
                walk_expr(dest, entity, ctx, out);
                if let Some(o) = send_options {
                    walk_expr(o, entity, ctx, out);
                }
            }
            RouteAction::Conditional {
                condition,
                then_actions,
                else_actions,
            } => {
                walk_expr(condition, entity, ctx, out);
                for a in then_actions {
                    walk_action(a, entity, ctx, out);
                }
                for a in else_actions {
                    walk_action(a, entity, ctx, out);
                }
            }
            RouteAction::Return { values }
            | RouteAction::Effect { args: values, .. }
            | RouteAction::ThrowCustom { args: values, .. }
            | RouteAction::Emit { args: values, .. }
            | RouteAction::CallRoute { args: values, .. } => {
                for e in values {
                    walk_expr(e, entity, ctx, out);
                }
            }
            RouteAction::Let { value, .. } => walk_expr(value, entity, ctx, out),
            RouteAction::Deploy {
                send_options,
                constructor_args,
                ..
            } => {
                for e in constructor_args {
                    walk_expr(e, entity, ctx, out);
                }
                if let Some(o) = send_options {
                    walk_expr(o, entity, ctx, out);
                }
            }
            RouteAction::OnRevert { action, throw } => { walk_action(action, entity, ctx, out); walk_action(throw, entity, ctx, out); }
            RouteAction::Rescue { action, .. } => walk_action(action, entity, ctx, out),
            RouteAction::UpdateCode {
                update_args,
                callback_args,
                ..
            } => {
                for e in update_args.iter().chain(callback_args.iter()) {
                    walk_expr(e, entity, ctx, out);
                }
            }
            RouteAction::For { iter, body, .. } => {
                walk_expr(iter, entity, ctx, out);
                for a in body {
                    walk_action(a, entity, ctx, out);
                }
            }
            RouteAction::Throw { .. } => {}
        }
}

/// The `Option` payloads of the checked expressions, by the Solidity scope of
/// their carrier. The source walk below knows declared types and a few
/// expression forms; `some(x + 1)` or `some(f(x))` has its type only here.
#[derive(Clone, Default)]
pub struct CheckedOptions {
    file: BTreeMap<String, Type>,
    entity: BTreeMap<String, BTreeMap<String, Type>>,
}

impl CheckedOptions {
    pub(crate) fn of_program(program: &Program) -> Self {
        let evm = crate::target::Domain::Evm;
        Self::collect(&crate::ir::checked::check_program(program, evm), &crate::ir::checked::check_specs(program, evm))
    }

    /// Specifications count too: a test contract uses the carriers the project
    /// file declares.
    pub(crate) fn collect(typed: &TypedProgram, specs: &CheckedSpecs) -> Self {
        let mut exprs: Vec<&TExpr> = Vec::new();
        exprs.extend(typed.constants.iter().map(|c| &c.value));
        exprs.extend(typed.defaults.iter().map(|d| &d.value));
        exprs.extend(typed.pure_fns.iter().map(|f| &f.body));
        for r in &typed.routes {
            r.guards.iter().for_each(|g| super::checked::guard_exprs(g, &mut exprs));
            r.phases.iter().for_each(|p| super::checked::phase_exprs(p, &mut exprs));
        }
        for s in &specs.specs {
            exprs.extend(s.exprs.values().chain(s.map_keys.values()));
        }
        let mut out = Self::default();
        for e in exprs {
            e.any(&mut |n| {
                out.add(&n.ty);
                false
            });
        }
        out
    }

    fn add(&mut self, ty: &Ty) {
        let mut inner = ty;
        while let Ty::Vec(t) = inner {
            inner = t;
        }
        let Ty::Option(payload) = inner else { return };
        self.add(payload);
        // Neither has a Solidity memory type, so no carrier can be printed.
        let Some(payload_ty) = source_type(payload) else { return };
        let mut root = &**payload;
        while let Ty::Option(t) | Ty::Vec(t) = root {
            root = t;
        }
        let scope = match root {
            Ty::Nominal(NominalTypeId { scope: DeclarationScope::Entity(e), .. }) => {
                self.entity.entry(e.clone()).or_default()
            }
            _ => &mut self.file,
        };
        scope.insert(option_struct_name(&payload_ty), payload_ty);
    }
}

/// `ty` as the source spells it; `None` for a map or a tuple.
fn source_type(ty: &Ty) -> Option<Type> {
    Some(match ty {
        Ty::Scalar(_) => Type::Simple(ty.to_string()),
        Ty::TypedAddress(e) => Type::TypedAddress(e.clone()),
        Ty::Nominal(id) => Type::Simple(id.name.clone()),
        Ty::Vec(t) => Type::Generic("Vec".into(), vec![source_type(t)?]),
        Ty::Option(t) => Type::Generic("Option".into(), vec![source_type(t)?]),
        Ty::Map(..) | Ty::Tuple(_) => return None,
    })
}

pub(crate) fn collect_option_inners(program: &Program, ctx: &EvmCtx) -> Vec<Type> {
    let (mut out, entities) = collect_option_inners_scoped(program, ctx);
    for scoped in entities.into_values() {
        out.extend(scoped);
    }
    sorted_inners(out)
}

fn sorted_inners(out: BTreeMap<String, Type>) -> Vec<Type> {
    let mut items: Vec<(u32, String, Type)> = out
        .into_iter()
        .map(|(name, inner)| (option_nesting_depth(&inner), name, inner))
        .collect();
    items.sort_by(|a, b| a.0.cmp(&b.0).then(a.1.cmp(&b.1)));
    items.into_iter().map(|(_, _, t)| t).collect()
}

/// The `Option` payloads the program uses, by the Solidity scope that
/// declares their carrier: file scope, or the contract of the entity whose
/// own record or enum is the innermost payload (it hides a program type of
/// the same name there).
fn collect_option_inners_scoped(
    program: &Program,
    ctx: &EvmCtx,
) -> (BTreeMap<String, Type>, BTreeMap<String, BTreeMap<String, Type>>) {
    let mut out = BTreeMap::new();
    let mut scoped: BTreeMap<String, BTreeMap<String, Type>> = BTreeMap::new();
    for lib in &program.libraries {
        let aliases: HashMap<&str, &Type> = program
            .type_aliases
            .iter()
            .chain(&lib.type_aliases)
            .map(|a| (a.name.as_str(), &a.ty))
            .collect();
        for pf in &lib.pure_fns {
            for ty in pf.params.iter().map(|p| &p.ty).chain([&pf.return_type]) {
                visit_ty(&resolve_aliases(ty, &aliases, 0), &mut out);
            }
        }
    }
    for rec in &program.records {
        for f in &rec.fields {
            visit_ty(&f.ty, &mut out);
        }
    }
    for en in &program.enums {
        for v in &en.variants {
            for t in &v.fields {
                visit_ty(t, &mut out);
            }
        }
    }
    for ta in &program.type_aliases {
        visit_ty(&ta.ty, &mut out);
    }
    for pf in &program.pure_fns {
        for p in &pf.params {
            visit_ty(&p.ty, &mut out);
        }
        visit_ty(&pf.return_type, &mut out);
        if let Some(entity) = program.entities.first() {
            let mut params: HashMap<String, Type> =
                pf.params.iter().map(|p| (p.name.clone(), p.ty.clone())).collect();
            walk_expr_bindings(&pf.body, entity, ctx, &mut out, &mut params);
        }
    }
    let mut outer = out;
    for entity in &program.entities {
        let mut out = BTreeMap::new();
        for m in &entity.members {
            visit_ty(&m.ty, &mut out);
            if let Some(d) = &m.default_value {
                walk_expr(d, entity, ctx, &mut out);
            }
            for tr in &m.transforms {
                walk_expr(&tr.body, entity, ctx, &mut out);
            }
        }
        for rec in &entity.records {
            for f in &rec.fields {
                visit_ty(&f.ty, &mut out);
            }
        }
        for en in &entity.enums {
            for v in &en.variants {
                for t in &v.fields {
                    visit_ty(t, &mut out);
                }
            }
        }
        for r in &entity.routes {
            for p in &r.params {
                visit_ty(&p.ty, &mut out);
            }
            if let Some(t) = &r.return_type {
                visit_ty(t, &mut out);
            }
            for a in r.body.all_actions() {
                walk_action(a, entity, ctx, &mut out);
            }
        }        // Macro bodies print in the routes that call them, or as their own
        // internal functions (outlined before the commit).
        for mac in &entity.macros {
            for p in &mac.params {
                visit_ty(&p.ty, &mut out);
            }
            visit_ty(&mac.return_type, &mut out);
            let mut params: HashMap<String, Type> =
                mac.params.iter().map(|p| (p.name.clone(), p.ty.clone())).collect();
            walk_expr_bindings(&mac.body, entity, ctx, &mut out, &mut params);
        }
        let local = |inner: &Type| {
            innermost_type_name(inner).is_some_and(|n| {
                entity.records.iter().any(|r| r.name == n) || entity.enums.iter().any(|e| e.name == n)
            })
        };
        let (own, file): (BTreeMap<_, _>, BTreeMap<_, _>) = out.into_iter().partition(|(_, t)| local(t));
        if !own.is_empty() {
            scoped.entry(entity.name.clone()).or_default().extend(own);
        }
        outer.extend(file);
    }
    outer.extend(ctx.checked_options.file.clone());
    for (entity, own) in &ctx.checked_options.entity {
        scoped.entry(entity.clone()).or_default().extend(own.clone());
    }
    (outer, scoped)
}

/// `ty` with the type aliases in `aliases` substituted (bounded against cycles).
fn resolve_aliases(ty: &Type, aliases: &HashMap<&str, &Type>, depth: u32) -> Type {
    match ty {
        Type::Simple(n) if depth < 16 => match aliases.get(n.as_str()) {
            Some(t) => resolve_aliases(t, aliases, depth + 1),
            None => ty.clone(),
        },
        Type::Generic(n, ps) => Type::Generic(
            n.clone(),
            ps.iter().map(|p| resolve_aliases(p, aliases, depth)).collect(),
        ),
        Type::Tuple(items) => Type::Tuple(items.iter().map(|t| resolve_aliases(t, aliases, depth)).collect()),
        _ => ty.clone(),
    }
}

fn is_primitive_option_payload(ty: &Type) -> bool {
    match ty {
        Type::Generic(n, ps) if n == "Option" && ps.len() == 1 => {
            is_primitive_option_payload(&ps[0])
        }
        Type::Generic(n, _) if n == "Vec" || n == "HashMap" => true,
        Type::TypedAddress(_) => true,
        Type::Tuple(_) => true,
        Type::Simple(name) => matches!(
            name.as_str(),
            "u8" | "u16"
                | "u32"
                | "u64"
                | "u128"
                | "usize"
                | "U256"
                | "i8"
                | "i16"
                | "i32"
                | "i64"
                | "i128"
                | "i256"
                | "int256"
                | "I256"
                | "bool"
                | "String"
                | "CamData"
                | "bytes"
                | "address"
                | "pubkey"
                | "bytes32"
                | "bytes4"
        ),
        Type::Generic(_, _) => true,
    }
}

fn option_payload_type_name(ty: &Type) -> Option<&str> {
    match ty {
        Type::Generic(n, ps) if n == "Option" && ps.len() == 1 => option_payload_type_name(&ps[0]),
        Type::Simple(name) if !is_primitive_option_payload(ty) => Some(name.as_str()),
        _ => None,
    }
}

/// [`option_payload_type_name`], through `Vec` as well: whose scope the payload
/// can be named in.
fn innermost_type_name(ty: &Type) -> Option<&str> {
    match ty {
        Type::Generic(n, ps) if (n == "Option" || n == "Vec") && ps.len() == 1 => innermost_type_name(&ps[0]),
        _ => option_payload_type_name(ty),
    }
}

fn emit_option_struct(inner: &Type) -> String {
    let sname = option_struct_name(inner);
    let tname = option_tag_name(inner);
    let payload_ty = payload_sol_ty(inner);
    format!(
        "enum {tname} {{ None, Some }}\nstruct {sname} {{\n    {tname} tag;\n    {payload_ty} some_0;\n}}\n\n"
    )
}

fn emit_option_structs<'a, I>(inners: I) -> String
where
    I: IntoIterator<Item = &'a Type>,
{
    let mut out = String::new();
    for inner in inners {
        out.push_str(&emit_option_struct(inner));
    }
    out
}

/// Options whose payload is a primitive / Vec / nested primitive Option.
pub(crate) fn gen_option_structs_primitive(program: &Program, ctx: &EvmCtx) -> String {
    let (file, _) = collect_option_inners_scoped(program, ctx);
    emit_option_structs(sorted_inners(file).iter().filter(|t| is_primitive_option_payload(t)))
}

/// File-scope options whose innermost named payload is the program record or
/// enum `type_name`.
pub(crate) fn gen_option_structs_for_named(
    program: &Program,
    ctx: &EvmCtx,
    type_name: &str,
) -> String {
    let (file, _) = collect_option_inners_scoped(program, ctx);
    emit_option_structs(
        sorted_inners(file)
            .iter()
            .filter(|t| option_payload_type_name(t) == Some(type_name)),
    )
}

/// Options declared in `entity`'s contract whose innermost payload is its own
/// record or enum `type_name`.
pub(crate) fn gen_entity_option_structs_for_named(
    program: &Program,
    ctx: &EvmCtx,
    entity: &str,
    type_name: &str,
) -> String {
    let (_, mut scoped) = collect_option_inners_scoped(program, ctx);
    emit_option_structs(
        sorted_inners(scoped.remove(entity).unwrap_or_default())
            .iter()
            .filter(|t| innermost_type_name(t) == Some(type_name)),
    )
}

/// `Option` carrier names (`Option_T` and its `Option_T_Tag`) of the EVM
/// output.
pub(crate) struct CarrierNames {
    /// Declared at file scope.
    pub file: Vec<String>,
    /// Per entity, the carriers its contract may name: its own, those its
    /// code uses, and those of the program records and enums it reaches.
    pub entity: BTreeMap<String, Vec<String>>,
    /// Per entity, carriers a reached program type needs whose payload the
    /// entity hides with its own record or enum of the same name: inside the
    /// contract their name means the entity's carrier.
    pub hidden: BTreeMap<String, Vec<String>>,
}

pub(crate) fn option_carrier_names(program: &Program, ctx: &EvmCtx) -> CarrierNames {
    let names = |m: &BTreeMap<String, Type>| -> Vec<String> {
        m.values().flat_map(|t| [option_struct_name(t), option_tag_name(t)]).collect()
    };
    let (file, _) = collect_option_inners_scoped(program, ctx);
    let mut per_entity = BTreeMap::new();
    let mut hidden_all = BTreeMap::new();
    for entity in &program.entities {
        let mut used = BTreeMap::new();
        let mut seen = std::collections::HashSet::new();
        let mut hidden = BTreeMap::new();
        let mut reach = |ty: &Type, used: &mut BTreeMap<String, Type>| {
            reach_program_types(ty, program, entity, false, &mut seen, used, &mut hidden)
        };
        for m in &entity.members {
            reach(&m.ty, &mut used);
        }
        for r in &entity.routes {
            for p in &r.params {
                reach(&p.ty, &mut used);
            }
            if let Some(t) = &r.return_type {
                reach(t, &mut used);
            }
            for a in r.body.all_actions() {
                walk_action(a, entity, ctx, &mut used);
            }
        }
        for t in entity.records.iter().flat_map(|r| r.fields.iter().map(|f| &f.ty)) {
            reach(t, &mut used);
        }
        for t in entity.enums.iter().flat_map(|e| e.variants.iter().flat_map(|v| v.fields.iter())) {
            reach(t, &mut used);
        }
        for t in entity
            .events
            .iter()
            .flat_map(|e| e.params.iter().map(|p| &p.ty))
            .chain(entity.errors.iter().flat_map(|e| e.params.iter().map(|p| &p.ty)))
        {
            reach(t, &mut used);
        }
        if let Some(own) = ctx.checked_options.entity.get(&entity.name) {
            used.extend(own.clone());
        }
        let inner: Vec<Type> = used.values().cloned().collect();
        for t in inner {
            reach(&Type::Generic("Option".into(), vec![t]), &mut used);
        }
        per_entity.insert(entity.name.clone(), names(&used));
        if !hidden.is_empty() {
            hidden_all.insert(entity.name.clone(), names(&hidden));
        }
    }
    CarrierNames { file: names(&file), entity: per_entity, hidden: hidden_all }
}

/// Options in `ty`, and in the fields of the program records and enums it
/// names that `entity` does not hide.
fn reach_program_types(
    ty: &Type,
    program: &Program,
    entity: &Entity,
    in_program: bool,
    seen: &mut std::collections::HashSet<String>,
    out: &mut BTreeMap<String, Type>,
    hidden_out: &mut BTreeMap<String, Type>,
) {
    let own = |n: &str| entity.records.iter().any(|r| r.name == n) || entity.enums.iter().any(|e| e.name == n);
    if in_program {
        let mut here = BTreeMap::new();
        visit_ty(ty, &mut here);
        for (name, inner) in here {
            if option_payload_type_name(&inner).is_some_and(own) {
                hidden_out.insert(name, inner);
            }
        }
    }
    visit_ty(ty, out);
    match ty {
        Type::Simple(n) => {
            let hidden = own(n);
            if hidden || !seen.insert(n.clone()) {
                return;
            }
            let fields: Vec<&Type> = program
                .records
                .iter()
                .filter(|r| r.name == *n)
                .flat_map(|r| r.fields.iter().map(|f| &f.ty))
                .chain(
                    program
                        .enums
                        .iter()
                        .filter(|e| e.name == *n)
                        .flat_map(|e| e.variants.iter().flat_map(|v| v.fields.iter())),
                )
                .collect();
            for f in fields {
                reach_program_types(f, program, entity, true, seen, out, hidden_out);
            }
        }
        Type::Generic(_, ps) => {
            ps.iter().for_each(|p| reach_program_types(p, program, entity, in_program, seen, out, hidden_out))
        }
        Type::Tuple(ts) => {
            ts.iter().for_each(|t| reach_program_types(t, program, entity, in_program, seen, out, hidden_out))
        }
        Type::TypedAddress(_) => {}
    }
}
