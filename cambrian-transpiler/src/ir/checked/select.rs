// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! Which pure functions and routes the checker owns. The rule is static and
//! syntactic, so it is decided before any checking and does not depend on
//! checker success.

use crate::analysis::builtin_registry::{context_field_ty, BuiltinId, EvmFn};
use crate::target::Domain;
use crate::ast::{
    is_init_route, Entity, Expr, ExprKind, FromClauseKind, Macro, MatchPattern, Pattern, Program,
    PureFn, Route, RouteAction, Type, UnaryOp,
};
use crate::ir::place::{defaulted_entry, map_levels, pushed_element, Place, StorageOp};

#[derive(Debug, Clone, PartialEq)]
pub enum Rejection {
    /// The result, or a parameter other than a flat `HashMap<K, V>`, holds a
    /// `HashMap` (storage-backed on EVM).
    StorageSignature,
    /// The body uses a form the checker does not model yet.
    Form(&'static str),
}

/// `Ok` iff the checker owns `pf`. `library` is the declaring library, whose
/// sibling functions and constants are in scope unqualified.
pub fn select_pure_fn(
    program: &Program,
    library: Option<&str>,
    pf: &PureFn,
) -> Result<(), Rejection> {
    let mut maps = Vec::new();
    for p in &pf.params {
        if storage_map(&p.ty) {
            maps.push(p.name.as_str());
        } else if mentions_map(&p.ty) {
            return Err(Rejection::StorageSignature);
        }
    }
    let ctx = Ctx {
        program,
        library,
        maps,
        route: false,
        macros: &[],
        macro_depth: 0,
    };
    if storage_map(&pf.return_type) {
        return ctx.map_result(&pf.body).map_err(Rejection::Form);
    }
    if mentions_map(&pf.return_type) {
        return Err(Rejection::StorageSignature);
    }
    ctx.expr(&pf.body).map_err(Rejection::Form)
}

/// `HashMap<K, V>` whose value is a scalar or again such a map: a storage
/// reference on EVM (C38).
fn storage_map(ty: &Type) -> bool {
    match ty {
        Type::Generic(name, params) if name == "HashMap" && params.len() == 2 => {
            !mentions_map(&params[0]) && (!mentions_map(&params[1]) || storage_map(&params[1]))
        }
        _ => false,
    }
}

/// `msg::` / `sys::` fields the checker types (on EVM).

/// `Ok` iff the checker owns `route` of `entity`: its guards, actions and the
/// member transforms that run in it.
pub fn select_route(program: &Program, entity: &Entity, route: &Route) -> Result<(), &'static str> {
    if route.recover_tag.is_some() {
        return Err("recover handler");
    }
    let types = crate::ir::scoped_types::ScopedTypes::new(
        program,
        crate::ir::ty::DeclarationScope::Entity(entity.name.clone()),
    );
    let declared = entity
        .members
        .iter()
        .map(|m| &m.ty)
        .chain(route.params.iter().map(|p| &p.ty))
        .chain(route.return_type.as_ref());
    for ty in declared {
        if types.resolve(ty).is_none() {
            return Err("type outside the checker");
        }
    }
    let outside = |name: &str| !program.entities.iter().any(|e| e.name == name);
    let mut deploys_outside = false;
    for a in route.body.all_actions() {
        crate::analysis::walk::for_each_action(a, &mut |a| {
            if let RouteAction::Deploy { entity, .. } = a {
                deploys_outside |= outside(entity);
            }
        });
    }
    if deploys_outside {
        return Err("`from` or `deploy` names an entity outside the program; transpile the whole project");
    }
    let mut ctx = Ctx {
        program,
        library: None,
        maps: entity
            .members
            .iter()
            .filter(|m| map_levels(&m.ty) > 0)
            .map(|m| m.name.as_str())
            .collect(),
        route: true,
        macros: &entity.macros,
        macro_depth: 0,
    };
    for f in &route.from_clauses {
        if f.kind == FromClauseKind::Entity && outside(&f.entity_name) {
            return Err("`from` or `deploy` names an entity outside the program; transpile the whole project");
        }
        if f.kind == FromClauseKind::Entity {
            ctx.all(&f.args)?;
        }
        ctx.all(&f.error_args)?;
    }
    for w in &route.where_clauses {
        ctx.expr(&w.condition)?;
        ctx.all(&w.error_args)?;
    }
    match &route.body {
        crate::ast::RouteBody::Unphased(actions) => ctx.actions(actions)?,
        crate::ast::RouteBody::Phased(phases) => {
            for p in phases {
                for w in &p.where_clauses {
                    ctx.expr(&w.condition)?;
                    ctx.all(&w.error_args)?;
                }
                ctx.actions(&p.actions)?;
            }
        }
        crate::ast::RouteBody::Mixed(..) => return Err("mixed body"),
    }
    let member_maps = ctx.maps.clone();
    for m in &entity.members {
        for t in m.transforms.iter().filter(|t| t.route_name == route.name) {
            if !t.params.iter().all(|p| matches!(p, Pattern::Ident(_) | Pattern::Wildcard)) {
                return Err("transform parameter pattern");
            }
            // A transform parameter shadows a member of the same name.
            ctx.maps = member_maps
                .iter()
                .copied()
                .filter(|n| !t.params.iter().any(|p| matches!(p, Pattern::Ident(x) if x == n)))
                .collect();
            if let Some(x) = pushed_element(&t.body, &m.name) {
                ctx.expr(&x)?;
                continue;
            }
            if map_levels(&m.ty) == 0 {
                let reset = matches!(t.body.kind, ExprKind::EmptyCollection)
                    && matches!(&m.ty, Type::Generic(n, _) if n == "Vec");
                if !reset {
                    ctx.expr(&t.body)?;
                }
                continue;
            }
            let ops = crate::ir::place::lower_map_transform_in(&m.name, &entity.members, &t.params, &t.body, is_init_route(route))
                .map_err(|_| "map transform shape")?;
            ctx.storage_ops(&ops)?;
        }
    }
    Ok(())
}

fn mentions_map(ty: &Type) -> bool {
    match ty {
        Type::Generic(name, params) => name == "HashMap" || params.iter().any(mentions_map),
        Type::Tuple(parts) => parts.iter().any(mentions_map),
        Type::Simple(_) | Type::TypedAddress(_) => false,
    }
}

struct Ctx<'a> {
    program: &'a Program,
    library: Option<&'a str>,
    /// `HashMap` parameters or members, read in place through storage: only
    /// `m[k]` and passing `m` on to another function use them.
    maps: Vec<&'a str>,
    /// Checking a route: members, `^m`, `msg::` / `sys::` and entity addresses
    /// are in scope.
    route: bool,
    /// The entity's macros, inlined at each `@name(args)`.
    macros: &'a [Macro],
    macro_depth: usize,
}

impl Ctx<'_> {
    fn knows_fn(&self, name: &str) -> bool {
        let in_library = self.library.is_some_and(|lib| {
            self.program
                .libraries
                .iter()
                .any(|l| l.name == lib && l.pure_fns.iter().any(|f| f.name == name))
        });
        in_library || self.program.pure_fns.iter().any(|f| f.name == name)
    }

    /// `L.f` with `L` a library declaring `f`.
    fn library_fn(&self, recv: &Expr, name: &str) -> bool {
        matches!(&recv.kind, ExprKind::Ident(l) if !self.maps.contains(&l.as_str())
            && self.program.libraries.iter().any(|x| x.name == *l && x.pure_fns.iter().any(|f| f.name == name)))
    }

    fn is_map(&self, e: &Expr) -> bool {
        matches!(&e.kind, ExprKind::Ident(n) if self.maps.contains(&n.as_str()))
    }

    /// `m` or `m[k]…` on a storage map, or `^m[k]…` on a member map.
    fn is_map_place(&self, e: &Expr) -> bool {
        match &e.kind {
            ExprKind::Index(base, _) => self.is_map_place(base) || self.is_temporal_map(base),
            _ => self.is_map(e),
        }
    }

    /// `^m` on a member map.
    fn is_temporal_map(&self, e: &Expr) -> bool {
        matches!(&e.kind, ExprKind::TemporalRef(n) if self.route && self.maps.contains(&n.as_str()))
    }

    fn map_keys(&self, e: &Expr) -> Result<(), &'static str> {
        match &e.kind {
            ExprKind::Index(base, key) => {
                self.map_keys(base)?;
                self.expr(key)
            }
            _ => Ok(()),
        }
    }

    fn is_entity(&self, e: &Expr) -> bool {
        matches!(&e.kind, ExprKind::Ident(n) if self.program.entities.iter().any(|x| x.name == *n))
    }

    fn options(&self, options: Option<&Expr>, raw: bool) -> Result<(), &'static str> {
        match options.map(|o| &o.kind) {
            None => Ok(()),
            Some(ExprKind::RecordConstruct(_, fields)) => {
                let mut seen = Vec::new();
                for (name, v) in fields {
                    let data = raw && matches!(name.as_str(), "data" | "payload");
                    if !(name == "value" || data) || seen.contains(&data) {
                        return Err("send options");
                    }
                    seen.push(data);
                    self.expr(v)?;
                }
                Ok(())
            }
            Some(_) => Err("send options"),
        }
    }

    fn actions(&self, actions: &[RouteAction]) -> Result<(), &'static str> {
        actions.iter().try_for_each(|a| self.action(a))
    }

    fn action(&self, a: &RouteAction) -> Result<(), &'static str> {
        match a {
            RouteAction::Let { pattern, value } => {
                let refutable = match pattern {
                    Pattern::Some(p) | Pattern::Deref(p) => matches!(**p, Pattern::Ident(_) | Pattern::Wildcard),
                    Pattern::None => true,
                    _ => false,
                };
                if !let_binder(pattern) && !refutable {
                    return Err("let pattern");
                }
                if self.binds_map(pattern) {
                    return Err("shadowed storage map");
                }
                self.expr(value)
            }
            RouteAction::Conditional {
                condition,
                then_actions,
                else_actions,
            } => {
                self.expr(condition)?;
                self.actions(then_actions)?;
                self.actions(else_actions)
            }
            RouteAction::Return { values } => self.all(values),
            RouteAction::Throw { .. } => Ok(()),
            RouteAction::ThrowCustom { args, .. } | RouteAction::Emit { args, .. } => self.all(args),
            RouteAction::CallRoute { args, .. } => self.all(args),
            RouteAction::Send {
                message,
                args,
                dest,
                send_options,
            } => {
                self.all(args)?;
                self.expr(dest)?;
                self.options(send_options.as_ref(), message.is_none())
            }
            RouteAction::VarCall {
                args,
                dest,
                send_options,
                ..
            } => {
                self.all(args)?;
                self.expr(dest)?;
                self.options(send_options.as_ref(), false)
            }
            RouteAction::Deploy {
                send_options,
                constructor_args,
                ..
            } => {
                self.all(constructor_args)?;
                self.options(send_options.as_ref(), false)
            }
            RouteAction::For { pattern, iter, body } => {
                if !let_binder(pattern) {
                    return Err("for pattern");
                }
                if self.binds_map(pattern) {
                    return Err("shadowed storage map");
                }
                let member_map = |m: &Expr| matches!(m.kind, ExprKind::Ident(_)) && self.is_map(m);
                match &iter.kind {
                    ExprKind::Range(lo, hi) => {
                        self.expr(lo)?;
                        self.expr(hi)?;
                    }
                    ExprKind::Ident(_) => {}
                    ExprKind::MethodCall(m, n, a)
                        if a.is_empty() && matches!(n.as_str(), "keys" | "values" | "iter") && member_map(m) => {}
                    // A `Vec` value (a call result, a literal, a local), copied
                    // before the first iteration.
                    ExprKind::MethodCall(xs, n, a) if a.is_empty() && n == "iter" => self.expr(xs)?,
                    _ => self.expr(iter)?,
                }
                self.actions(body)
            }
            RouteAction::Effect { .. } | RouteAction::UpdateCode { .. } => Ok(()),
            RouteAction::Rescue { .. } => Err("platform action"),
            RouteAction::OnRevert { action, throw } => {
                self.action(action)?;
                self.action(throw)
            }
        }
    }

    fn place(&self, p: &Place<&Expr>) -> Result<(), &'static str> {
        match p {
            Place::Member(_) => Ok(()),
            Place::Index(base, key) => {
                self.place(base)?;
                self.expr(key)
            }
        }
    }

    /// A storage map place, `^m` on a member map included.
    fn map_valued(&self, e: &Expr) -> bool {
        self.is_map_place(e) || self.is_temporal_map(e)
    }

    fn alias_place(&self, e: &Expr) -> Result<(), &'static str> {
        match &e.kind {
            ExprKind::Ident(_) if self.is_map(e) => Ok(()),
            ExprKind::TemporalRef(_) if self.is_temporal_map(e) => Ok(()),
            ExprKind::Index(base, key) if self.is_map_place(e) => {
                self.alias_place(base)?;
                self.expr(key)
            }
            _ => self.expr(e),
        }
    }

    fn storage_ops(&self, ops: &[StorageOp<&Expr>]) -> Result<(), &'static str> {
        for op in ops {
            match op {
                StorageOp::MapInsert(p, k, v) | StorageOp::MapUpdate(p, k, v) => {
                    self.place(p)?;
                    self.expr(k)?;
                    self.expr(v)?;
                }
                StorageOp::MapRemove(p, k) => {
                    self.place(p)?;
                    self.expr(k)?;
                }
                StorageOp::MapClear(p) => self.place(p)?,
                StorageOp::Entry(p, k, inner) => {
                    self.place(p)?;
                    self.expr(k)?;
                    self.storage_ops(inner)?;
                }
                StorageOp::Alias(name, value, inner) => {
                    // The alias names a map place (the member itself or an
                    // inner map): only the keys on the way are values.
                    self.alias_place(defaulted_entry(value).unwrap_or(value))?;
                    let mut maps = self.maps.clone();
                    maps.push(name);
                    Ctx { maps, ..*self }.storage_ops(inner)?;
                }
                StorageOp::Let(pattern, v, inner) => {
                    if !let_binder(pattern) {
                        return Err(expr_let_rejection(pattern));
                    }
                    let read = matches!(pattern, Pattern::Ident(n) if crate::ir::place::ops_mention(inner, n));
                    let discarded = crate::ir::place::discarded_map_tuple(pattern, v, read, |e| self.map_valued(e));
                    match (self.expr(v), pattern) {
                        (Ok(()), _) => self.storage_ops(inner)?,
                        (Err(_), _) if discarded.is_some() => {
                            self.all_refs(&discarded.unwrap())?;
                            self.storage_ops(inner)?;
                        }
                        // `let x = ^m` (or another map place the lowering
                        // keeps as a value): `x` aliases the place.
                        (Err(why), Pattern::Ident(name)) if self.map_valued(v) => {
                            self.alias_place(v).map_err(|_| why)?;
                            let mut maps = self.maps.clone();
                            maps.push(name);
                            Ctx { maps, ..*self }.storage_ops(inner)?;
                        }
                        (Err(why), _) => return Err(why),
                    }
                }
                StorageOp::If(c, t, f) => {
                    self.expr(c)?;
                    self.storage_ops(t)?;
                    if let Some(f) = f {
                        self.storage_ops(f)?;
                    }
                }
            }
        }
        Ok(())
    }

    fn binds_map(&self, p: &Pattern) -> bool {
        match p {
            Pattern::Ident(n) => self.maps.contains(&n.as_str()),
            Pattern::Tuple(ps) => ps.iter().any(|p| self.binds_map(p)),
            Pattern::Deref(p) | Pattern::Some(p) => self.binds_map(p),
            Pattern::Wildcard | Pattern::None => false,
        }
    }

    fn all_refs(&self, items: &[&Expr]) -> Result<(), &'static str> {
        items.iter().try_for_each(|e| self.expr(e))
    }

    fn all(&self, items: &[Expr]) -> Result<(), &'static str> {
        items.iter().try_for_each(|e| self.expr(e))
    }

    fn expr(&self, e: &Expr) -> Result<(), &'static str> {
        match &e.kind {
            ExprKind::EnumVariantWithData(ns, name, args)
                if ns == "evm"
                    && EvmFn::of(name, args.len()).is_some()
                    // Chain-state reads: a Solidity `pure` function cannot hold them.
                    && (self.route || !matches!(name.as_str(), "balance" | "blockhash" | "codeSize")) =>
            {
                self.all(args)
            }
            ExprKind::EnumVariant(ns, _) | ExprKind::EnumVariantWithData(ns, _, _)
                if ns == "evm" =>
            {
                Err("evm intrinsic")
            }
            ExprKind::EnumVariant(ns, _) | ExprKind::EnumVariantWithData(ns, _, _)
                if ns == "gosh" =>
            {
                Err("platform form")
            }
            ExprKind::MethodCall(recv, name, args)
                if matches!(name.as_str(), "exists" | "contains") && args.len() == 1 && self.is_map_place(recv) =>
            {
                if let ExprKind::Index(..) = recv.kind {
                    self.map_keys(recv)?;
                }
                self.expr(&args[0])
            }
            ExprKind::MethodCall(m, n, a)
                if a.is_empty()
                    // A map parameter has a key array for `keys` / `is_empty` uses only.
                    && matches!(n.as_str(), "keys" | "is_empty" | "len")
                    && matches!(m.kind, ExprKind::Ident(_))
                    && self.is_map(m) =>
            {
                Ok(())
            }
            ExprKind::MethodCall(m, n, a)
                if a.is_empty()
                    && self.route
                    && matches!(n.as_str(), "len" | "is_empty")
                    && matches!(m.kind, ExprKind::Index(..))
                    && self.is_map_place(m) =>
            {
                self.map_keys(m)
            }
            ExprKind::MethodCall(r, n, a)
                if n == "collect"
                    && a.is_empty()
                    && matches!(&r.kind, ExprKind::MethodCall(m, k, b)
                        if k == "keys" && b.is_empty() && matches!(m.kind, ExprKind::Ident(_)) && self.is_map(m)) =>
            {
                Ok(())
            }
            ExprKind::MethodCall(recv, ..) if self.is_temporal_map(recv) => Err(TEMPORAL_MAP),
            ExprKind::TemporalRef(_) if self.is_temporal_map(e) => Err(TEMPORAL_MAP),
            ExprKind::MethodCall(recv, n, _)
                if self.is_map_place(recv)
                    && !matches!(n.as_str(), "fold" | "collect") =>
            {
                Err("storage map use")
            }
            ExprKind::Ident(_) if self.is_map(e) => Err("storage map use"),
            ExprKind::Index(..) if self.is_map_place(e) => self.map_keys(e),
            ExprKind::TemporalRef(n) if self.route && !self.maps.contains(&n.as_str()) => Ok(()),
            ExprKind::MacroRef(name, args) if self.route => self.macro_call(name, args),
            ExprKind::MethodCall(recv, name, args) if self.library_fn(recv, name) => args
                .iter()
                .filter(|a| !self.is_map(a))
                .try_for_each(|a| self.expr(a)),
            ExprKind::MsgField(f) if self.route && context_field_ty("msg", f, Domain::Evm).is_some() => Ok(()),
            ExprKind::SysField(f)
                if self.route
                    && (matches!(f.as_str(), "blockNumber" | "number" | "chainId")
                        || context_field_ty("sys", f, Domain::Evm).is_some()) =>
            {
                Ok(())
            }
            ExprKind::MethodCall(recv, name, args)
                if self.route && name == "address" && self.is_entity(recv) =>
            {
                self.all(args)
            }
            ExprKind::FieldAccess(base, name) if self.route && name == "address" && self.is_entity(base) => {
                Ok(())
            }
            ExprKind::IntLiteral(_)
            | ExprKind::BoolLiteral(_)
            | ExprKind::StringLiteral(_)
            | ExprKind::Ident(_)
            | ExprKind::None
            | ExprKind::EnumVariant(..) => Ok(()),
            ExprKind::BinOp(l, _, r) => {
                self.expr(l)?;
                self.expr(r)
            }
            ExprKind::UnaryOp(UnaryOp::Deref, inner)
                if !self.route && matches!(inner.kind, ExprKind::Ident(_)) =>
            {
                Ok(())
            }
            ExprKind::UnaryOp(UnaryOp::Deref, _) => Err("deref"),
            ExprKind::UnaryOp(_, inner) | ExprKind::Cast(inner, _) | ExprKind::Some(inner) => {
                self.expr(inner)
            }
            ExprKind::FieldAccess(base, _) => self.expr(base),
            ExprKind::If(c, t, Some(e)) => {
                self.expr(c)?;
                self.expr(t)?;
                self.expr(e)
            }
            ExprKind::If(_, _, None) => Err("if without else"),
            ExprKind::Let(p, v, body) => {
                // In a pure fn the checker refuses the refutable patterns (X01).
                if !let_binder(p) && (self.route || !matches!(p, Pattern::Some(_) | Pattern::None | Pattern::Deref(_))) {
                    return Err(expr_let_rejection(p));
                }
                if self.binds_map(p) {
                    return Err("shadowed storage parameter");
                }
                let plain = self.expr(v).and_then(|_| self.expr(body));
                let read = matches!(p, Pattern::Ident(n) if crate::ir::place::mentions(body, n));
                if plain.is_err() {
                    if let Some(items) = crate::ir::place::discarded_map_tuple(p, v, read, |e| self.map_valued(e)) {
                        self.all_refs(&items)?;
                        return self.expr(body);
                    }
                }
                // `let x = m[k]` on an inner map: `x` aliases the place.
                match (plain, p) {
                    (Err(why), Pattern::Ident(name)) => {
                        let place = defaulted_entry(v).unwrap_or(v);
                        if !self.map_valued(place) {
                            return Err(why);
                        }
                        self.alias_place(place)?;
                        let mut maps = self.maps.clone();
                        maps.push(name);
                        Ctx { maps, ..*self }.expr(body).map_err(|_| why)
                    }
                    (r, _) => r,
                }
            }
            ExprKind::Match(subject, arms) => {
                self.expr(subject)?;
                for arm in arms {
                    let ok = match &arm.pattern {
                        MatchPattern::EnumVariantWithData(_, _, ps) => ps.iter().all(let_binder),
                        MatchPattern::Some(p) => matches!(p, Pattern::Ident(_) | Pattern::Wildcard),
                        _ => true,
                    };
                    if !ok {
                        return Err("match pattern");
                    }
                    let shadows = match &arm.pattern {
                        MatchPattern::EnumVariantWithData(_, _, ps) => {
                            ps.iter().any(|p| self.binds_map(p))
                        }
                        MatchPattern::Some(p) => self.binds_map(p),
                        MatchPattern::Ident(n) => self.maps.contains(&n.as_str()),
                        _ => false,
                    };
                    if shadows {
                        return Err("shadowed storage parameter");
                    }
                    self.expr(&arm.body)?;
                }
                Ok(())
            }
            // `Lib::f(m)` passes a storage map as `Lib.f(m)` and `f(m)` do.
            ExprKind::EnumVariantWithData(lib, f, args)
                if self.program.libraries.iter().any(|l| l.name == *lib && l.pure_fns.iter().any(|p| p.name == *f)) =>
            {
                args.iter().filter(|a| !self.is_map(a)).try_for_each(|a| self.expr(a))
            }
            ExprKind::Tuple(items) | ExprKind::EnumVariantWithData(_, _, items) => self.all(items),
            ExprKind::RecordConstruct(_, fields) => {
                fields.iter().try_for_each(|(_, v)| self.expr(v))
            }
            ExprKind::RecordUpdate(base, fields) => {
                self.expr(base)?;
                fields.iter().try_for_each(|(_, v)| self.expr(v))
            }
            ExprKind::FnCall(name, args) if name == "address" && args.len() == 1 && !self.knows_fn(name) => {
                self.expr(&args[0])
            }
            ExprKind::AddressOf { args, with_params, .. } if with_params.is_empty() => self.all(args),
            // `hashOf()` hashes the empty encoding: `keccak256(abi.encode())`.
            ExprKind::FnCall(name, args) if name == "hashOf" && !self.knows_fn(name) => self.all(args),
            ExprKind::FnCall(name, args)
                if self.route && name == "addressOf" && !self.knows_fn(name) =>
            {
                match args.as_slice() {
                    [state] => match &state.kind {
                        ExprKind::MethodCall(recv, m, args) if m == "state" && self.is_entity(recv) => {
                            self.all(args)
                        }
                        _ => Err("addressOf argument"),
                    },
                    _ => Err("addressOf argument"),
                }
            }
            ExprKind::FnCall(name, args) => {
                if !self.knows_fn(name) {
                    return Err("call to a non-pure-fn name");
                }
                args.iter()
                    .filter(|a| !self.is_map(a))
                    .try_for_each(|a| self.expr(a))
            }
            ExprKind::NamespacedCall {
                namespace,
                name,
                args,
                type_params,
            } => {
                if !type_params.is_empty()
                    || BuiltinId::namespaced(namespace, name, args.len()).is_none()
                {
                    return Err("namespaced call");
                }
                self.all(args)
            }
            ExprKind::MethodCall(recv, name, args) if name == "fold" && args.len() == 2 => {
                self.chain(recv)?;
                self.expr(&args[0])?;
                self.closure(&args[1], 2)
            }
            ExprKind::MethodCall(recv, name, args)
                if !self.route
                    && name == "collect"
                    && args.is_empty()
                    && matches!(&recv.kind, ExprKind::MethodCall(_, n, _) if n == "split") =>
            {
                self.expr(recv)
            }
            ExprKind::MethodCall(recv, name, args) if name == "collect" && args.is_empty() => self.chain(recv),
            ExprKind::For(p, it, body) => {
                if !param_binder(p) {
                    return Err("for pattern");
                }
                if self.binds_map(p) {
                    return Err("shadowed storage parameter");
                }
                self.chain(it)?;
                self.expr(body)
            }
            ExprKind::MethodCall(recv, name, args) => {
                if !matches!((name.as_str(), args.len()), ("len" | "length" | "is_empty", 0) | ("split", 1)) {
                    return Err("method call");
                }
                self.expr(recv)?;
                self.all(args)
            }
            ExprKind::Block(_) => Err("block"),
            ExprKind::Closure(..) => Err("closure"),
            ExprKind::Range(..) => Err("range"),
            ExprKind::Index(xs, i) => {
                self.expr(xs)?;
                self.expr(i)
            }
            ExprKind::ArrayLit(items) => self.all(items),
            // The checker types `{}` from its target: an empty `Vec`, or a
            // record's default value.
            ExprKind::EmptyCollection => Ok(()),
            ExprKind::BytesLiteral(_) => Ok(()),
            _ => Err("context or test-only form"),
        }
    }
}

impl Ctx<'_> {
    /// The body of a pure fn returning a map: every result is a storage map
    /// parameter or an inner map of one.
    fn map_result(&self, e: &Expr) -> Result<(), &'static str> {
        match &e.kind {
            ExprKind::Ident(_) if self.is_map(e) => Ok(()),
            ExprKind::Index(..) if self.is_map_place(e) => self.map_keys(e),
            ExprKind::If(c, t, Some(f)) => {
                self.expr(c)?;
                self.map_result(t)?;
                self.map_result(f)
            }
            ExprKind::Let(p, v, body) if let_binder(p) && !self.binds_map(p) => {
                self.expr(v)?;
                self.map_result(body)
            }
            ExprKind::FnCall(..) | ExprKind::EnumVariantWithData(..) => self.expr(e),
            _ => Err("map result without a storage origin"),
        }
    }

    fn iterable(&self, it: &Expr) -> Result<(), &'static str> {
        match &it.kind {
            ExprKind::MethodCall(xs, n, a) if n == "iter" && a.is_empty() => self.iterable(xs),
            ExprKind::MethodCall(m, n, a)
                if (n == "keys" || n == "values")
                    && a.is_empty()
                    && matches!(m.kind, ExprKind::Ident(_))
                    && self.is_map(m) =>
            {
                Ok(())
            }
            ExprKind::Range(lo, hi) => {
                self.expr(lo)?;
                self.expr(hi)
            }
            ExprKind::Ident(_) if self.is_map(it) => Ok(()),
            _ => self.expr(it),
        }
    }

    /// `src.<iter|filter|map|take|enumerate>*` over an iterable source.
    fn chain(&self, recv: &Expr) -> Result<(), &'static str> {
        let mut base = recv;
        while let ExprKind::MethodCall(r, n, a) = &base.kind {
            match (n.as_str(), a.as_slice()) {
                ("filter" | "map", [c]) => self.closure(c, 1)?,
                ("take", [n]) => self.expr(n)?,
                ("iter" | "enumerate", []) => {}
                _ => break,
            }
            base = r;
        }
        self.iterable(base)
    }

    fn closure(&self, c: &Expr, arity: usize) -> Result<(), &'static str> {
        match &c.kind {
            ExprKind::Closure(ps, body) if ps.len() == arity && ps.iter().all(param_binder) => {
                if ps.iter().any(|p| self.binds_map(p)) {
                    return Err("shadowed storage parameter");
                }
                let mut names = Vec::new();
                ps.iter().for_each(|p| pattern_names(p, &mut names));
                let mut body = (**body).clone();
                crate::ast::map_expr(&mut body, &mut |x| {
                    if let ExprKind::UnaryOp(UnaryOp::Deref, inner) = &x.kind {
                        if matches!(&inner.kind, ExprKind::Ident(n) if names.contains(n)) {
                            *x = (**inner).clone();
                        }
                    }
                });
                self.expr(&body)
            }
            _ => Err("closure"),
        }
    }
}

impl Ctx<'_> {
    /// `@name(args)` is its body under `let` bindings of the parameters.
    fn macro_call(&self, name: &str, args: &[Expr]) -> Result<(), &'static str> {
        let Some(m) = self.macros.iter().find(|m| m.name == name) else {
            return Err("unknown macro");
        };
        if self.macro_depth >= MACRO_DEPTH {
            return Err("recursive macro");
        }
        if mentions_map(&m.return_type) || m.params.iter().any(|p| mentions_map(&p.ty)) {
            return Err("macro with a map parameter or result");
        }
        if m.params.iter().any(|p| self.maps.contains(&p.name.as_str())) {
            return Err("shadowed storage map");
        }
        self.all(args)?;
        Ctx {
            macro_depth: self.macro_depth + 1,
            maps: self.maps.clone(),
            ..*self
        }
        .expr(&m.body)
    }
}

/// Why `^m_map.len()`, `.keys()`, `.exists(k)` or a bare `^m_map` is refused.
const TEMPORAL_MAP: &str =
    "`^member` of a whole map: only an entry, `^member[key]`, can be read; `len`, `is_empty`, `keys`, `exists` and iteration work on the map before the update, without `^`";

/// Deeper macro nesting is taken as recursion.
const MACRO_DEPTH: usize = 16;

fn pattern_names(p: &Pattern, out: &mut Vec<String>) {
    match p {
        Pattern::Ident(n) => out.push(n.clone()),
        Pattern::Tuple(ps) => ps.iter().for_each(|p| pattern_names(p, out)),
        Pattern::Deref(p) | Pattern::Some(p) => pattern_names(p, out),
        Pattern::Wildcard | Pattern::None => {}
    }
}

/// A closure or `for` parameter: a `let` binder, or `*x` read as `x`.
fn param_binder(p: &Pattern) -> bool {
    match p {
        Pattern::Deref(inner) => param_binder(inner),
        Pattern::Tuple(ps) => ps.iter().all(param_binder),
        p => let_binder(p),
    }
}

/// Only a route action or a `pure fn` can unwrap: a failed `let some` in an
/// expression would need a failure path through the enclosing transform.
fn expr_let_rejection(p: &Pattern) -> &'static str {
    match p {
        Pattern::Some(_) | Pattern::None => "`let some` / `let none` inside an expression (unwrap in a route action instead)",
        _ => "let pattern",
    }
}

fn let_binder(p: &Pattern) -> bool {
    match p {
        Pattern::Ident(_) | Pattern::Wildcard => true,
        Pattern::Tuple(ps) => ps.iter().all(let_binder),
        Pattern::Deref(_) | Pattern::Some(_) | Pattern::None => false,
    }
}
