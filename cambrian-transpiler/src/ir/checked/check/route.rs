// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! Routes as checking units: a route with its guards, all its phases and the
//! member transforms that run in it (P11b-1).
//!
//! Every member read carries its [`StateVersion`] (C28): a plain `m` reads
//! the state the phase began with, `^m` the state after its commit. Message
//! arguments are checked against the receiving route's parameters, event and
//! error arguments against their declarations.

use super::{Checker, RouteScope, R};
use crate::ast::{
    is_init_route, Entity, ErrorDecl, Expr, FromClause, FromClauseKind, Pattern, Program,
    Route, RouteAction, RouteBody, Span, Type, WhereClause,
};
use crate::ir::checked::{
    Action, Binder, CheckError, CheckedPhase, CheckedRoute, CheckedTransform, Guard,
    MessageTarget, Sender, TExpr, ThrowTarget, Update, UpgradeKind,
};
use crate::ir::place::{defaulted_entry, map_levels, pushed_element, Place, StorageOp};
use crate::ir::ty::{DeclarationScope, Scalar, Ty};
use crate::target::Domain;

fn fail(span: Span, code: &'static str, message: String) -> CheckError {
    CheckError {
        code,
        owner: String::new(),
        span: Some(span),
        message,
    }
}

pub(super) fn check_route(
    program: &Program,
    domain: Domain,
    entity: &Entity,
    route: &Route,
) -> R<CheckedRoute> {
    let mut c = Checker::new(
        program,
        domain,
        DeclarationScope::Entity(entity.name.clone()),
        None,
    );
    let mut members = Vec::new();
    for m in &entity.members {
        let ty = c.types.resolve(&m.ty).ok_or_else(|| {
            fail(m.span, "Y02", format!("unknown type of member `{}`", m.name))
        })?;
        members.push((m.name.clone(), ty));
    }
    c.route = Some(RouteScope { entity, members });
    let mut params = Vec::new();
    let mut param_types = Vec::new();
    for p in &route.params {
        let ty = c.types.resolve(&p.ty).ok_or_else(|| {
            fail(route.span, "Y02", format!("unknown type of parameter `{}`", p.name))
        })?;
        param_types.push(ty.clone());
        params.push(c.bind(&p.name, ty.clone()));
    }
    let result = match &route.return_type {
        Some(t) => Some(
            c.types
                .resolve(t)
                .ok_or_else(|| fail(route.span, "Y02", "unknown result type".into()))?,
        ),
        None => None,
    };
    let mut guards = Vec::new();
    for f in &route.from_clauses {
        guards.push(c.from_guard(route, f)?);
    }
    for w in &route.where_clauses {
        c.v20 = true;
        let guard = c.where_guard(route.span, w);
        c.v20 = false;
        guards.push(guard?);
    }
    let unit = Unit {
        entity,
        route,
        param_types: &param_types,
        result: result.as_ref(),
    };
    let phases = match &route.body {
        RouteBody::Unphased(actions) => vec![c.phase(&unit, None, &[], actions)?],
        RouteBody::Phased(blocks) => blocks
            .iter()
            .map(|b| c.phase(&unit, Some(&b.name), &b.where_clauses, &b.actions))
            .collect::<R<_>>()?,
        RouteBody::Mixed(..) => return Err(fail(route.span, "V54", "mixed route body".into())),
    };
    Ok(CheckedRoute {
        entity: entity.name.clone(),
        name: route.name.clone(),
        params,
        result,
        guards,
        phases,
        bindings: c.bindings,
        macro_roots: c.macro_roots,
    })
}

struct Unit<'u> {
    entity: &'u Entity,
    route: &'u Route,
    param_types: &'u [Ty],
    result: Option<&'u Ty>,
}

impl Checker<'_> {
    fn phase(
        &mut self,
        unit: &Unit,
        name: Option<&str>,
        wheres: &[WhereClause],
        actions: &[RouteAction],
    ) -> R<CheckedPhase> {
        let guards = wheres
            .iter()
            .map(|w| self.where_guard(unit.route.span, w))
            .collect::<R<_>>()?;
        let mut transforms = Vec::new();
        for m in &unit.entity.members {
            for t in m.transforms.iter().filter(|t| {
                t.route_name == unit.route.name && t.phase.as_deref() == name
            }) {
                let depth = self.scope.len();
                let mut binders = Vec::new();
                for (p, ty) in t.params.iter().zip(unit.param_types) {
                    binders.push(match p {
                        Pattern::Ident(n) => {
                            Binder::Bind(self.bind(n, ty.clone()))
                        }
                        _ => Binder::Wildcard,
                    });
                }
                let update = self.transform(unit, &m.name, &m.ty, &t.params, &t.body);
                self.scope.truncate(depth);
                transforms.push(CheckedTransform {
                    member: m.name.clone(),
                    ty: self.member_ty(&m.name).expect("transform of a declared member"),
                    params: binders,
                    update: update?,
                });
            }
        }
        let (orders, _) = crate::analysis::temporal::build_temporal_orders(unit.entity);
        if let Some(order) = orders.iter().find(|o| o.route_name == unit.route.name) {
            transforms.sort_by_key(|t| {
                order
                    .order
                    .iter()
                    .position(|n| *n == t.member)
                    .unwrap_or(usize::MAX)
            });
        }
        let actions = self.actions(unit, actions)?;
        Ok(CheckedPhase {
            name: name.map(str::to_owned),
            guards,
            transforms,
            actions,
        })
    }

    fn transform(&mut self, unit: &Unit, member: &str, ty: &Type, params: &[Pattern], body: &Expr) -> R<Update> {
        let member_ty = self.member_ty(member).expect("transform of a declared member");
        if let (Ty::Vec(t), Some(x)) = (&member_ty, pushed_element(body, member)) {
            return Ok(Update::Push(self.check_against(&x, t)?));
        }
        if map_levels(ty) == 0 {
            return Ok(Update::Value(self.check_against(body, &member_ty)?));
        }
        let ops = crate::ir::place::lower_map_transform_in(
            member,
            &unit.entity.members,
            params,
            body,
            is_init_route(unit.route),
        )
        .map_err(|_| self.error("E17", body.id, "map transform does not lower".into()))?;
        Ok(Update::Map(self.storage_ops(&ops)?))
    }

    /// The map type at `place`.
    fn place_ty(&self, place: &Place<TExpr>) -> Ty {
        match place {
            Place::Member(m) => self.member_ty(m).expect("place of a declared member"),
            Place::Index(base, _) => match self.place_ty(base) {
                Ty::Map(_, v) => *v,
                other => other,
            },
        }
    }

    fn typed_place(&mut self, place: &Place<&Expr>) -> R<Place<TExpr>> {
        Ok(match place {
            Place::Member(m) => Place::Member(m.clone()),
            Place::Index(base, key) => {
                let base = self.typed_place(base)?;
                let Ty::Map(k, _) = self.place_ty(&base) else {
                    return Err(self.error("Y03", key.id, "index of a non-map place".into()));
                };
                let key = self.check_against(key, &k)?;
                Place::Index(Box::new(base), key)
            }
        })
    }

    fn storage_ops(&mut self, ops: &[StorageOp<&Expr>]) -> R<Vec<StorageOp<TExpr, Binder>>> {
        let mut out = Vec::new();
        for op in ops {
            // The inner ops already act on the aliased place; the alias name
            // only stays readable in their values.
            if let StorageOp::Alias(name, e, inner) = op {
                let map = self.infer_settled(defaulted_entry(e).unwrap_or(e))?;
                self.aliases.push((self.scope.len(), name.clone(), map));
                let inner = self.storage_ops(inner);
                self.aliases.pop();
                out.extend(inner?);
                continue;
            }
            out.push(match op {
                StorageOp::MapInsert(p, k, v) | StorageOp::MapUpdate(p, k, v) => {
                    let place = self.typed_place(p)?;
                    let Ty::Map(kt, vt) = self.place_ty(&place) else {
                        return Err(self.error("Y03", k.id, "write to a non-map place".into()));
                    };
                    let k = self.check_against(k, &kt)?;
                    let v = self.check_against(v, &vt)?;
                    if matches!(op, StorageOp::MapInsert(..)) {
                        StorageOp::MapInsert(place, k, v)
                    } else {
                        StorageOp::MapUpdate(place, k, v)
                    }
                }
                StorageOp::MapRemove(p, k) => {
                    let place = self.typed_place(p)?;
                    let Ty::Map(kt, _) = self.place_ty(&place) else {
                        return Err(self.error("Y03", k.id, "remove from a non-map place".into()));
                    };
                    let k = self.check_against(k, &kt)?;
                    StorageOp::MapRemove(place, k)
                }
                StorageOp::MapClear(p) => StorageOp::MapClear(self.typed_place(p)?),
                StorageOp::Entry(p, k, inner) => {
                    let place = self.typed_place(p)?;
                    let Ty::Map(kt, _) = self.place_ty(&place) else {
                        return Err(self.error("Y03", k.id, "entry of a non-map place".into()));
                    };
                    let k = self.check_against(k, &kt)?;
                    StorageOp::Entry(place, k, self.storage_ops(inner)?)
                }
                StorageOp::Let(pattern, v, inner) => {
                    if let Ok(inner) = self.map_alias_let(pattern, v, |c| c.storage_ops(inner))? {
                        out.extend(inner);
                        continue;
                    }
                    let wild = Pattern::Wildcard;
                    let swapped = self.discarded_value(pattern, v, |n| crate::ir::place::ops_mention(inner, n));
                    let (pattern, v) = match &swapped {
                        Some(x) => (&wild, x),
                        None => (pattern, *v),
                    };
                    let depth = self.scope.len();
                    let (binder, value) = self.let_binding(pattern, v)?;
                    let inner = self.storage_ops(inner);
                    self.scope.truncate(depth);
                    let value = self.close_let(&binder, value)?;
                    StorageOp::Let(binder, value, inner?)
                }
                StorageOp::If(cond, t, f) => {
                    let cond = self.check_against(cond, &Ty::BOOL)?;
                    let t = self.storage_ops(t)?;
                    let f = f.as_ref().map(|f| self.storage_ops(f)).transpose()?;
                    StorageOp::If(cond, t, f)
                }
                StorageOp::Alias(..) => unreachable!("aliases are spliced above"),
            });
        }
        Ok(out)
    }

    fn actions(&mut self, unit: &Unit, actions: &[RouteAction]) -> R<Vec<Action>> {
        let mut out = Vec::new();
        let mut lets = Vec::new();
        for a in actions {
            if let RouteAction::Let { pattern: Pattern::Some(inner), value } = a {
                let value = self.infer_settled(value)?;
                let Ty::Option(payload) = value.ty.clone() else {
                    return Err(self.error("Y05", value.id, format!("`some(..)` cannot match a value of type `{}`", value.ty)));
                };
                let binder = self.binder(inner, &payload, value.id)?;
                out.push(Action::LetSome(binder, value));
                continue;
            }
            if let RouteAction::Let { pattern: Pattern::None, value } = a {
                let value = self.infer_settled(value)?;
                if !matches!(value.ty, Ty::Option(_)) {
                    return Err(self.error("Y05", value.id, format!("`none` cannot match a value of type `{}`", value.ty)));
                }
                out.push(Action::LetNone(value));
                continue;
            }
            if let RouteAction::Let { pattern, value } = a {
                let pattern = match pattern {
                    Pattern::Deref(inner) => &**inner,
                    p => p,
                };
                let (binder, value) = self.let_binding(pattern, value)?;
                lets.push(out.len());
                out.push(Action::Let(binder, value));
                continue;
            }
            out.push(self.action(unit, a)?);
        }
        for i in lets {
            if let Action::Let(binder, value) = &out[i] {
                let (binder, value) = (binder.clone(), value.clone());
                let value = self.close_let(&binder, value)?;
                out[i] = Action::Let(binder, value);
            }
        }
        Ok(out)
    }

    fn block(&mut self, unit: &Unit, actions: &[RouteAction]) -> R<Vec<Action>> {
        let depth = self.scope.len();
        let out = self.actions(unit, actions);
        self.scope.truncate(depth);
        out
    }

    fn action(&mut self, unit: &Unit, a: &RouteAction) -> R<Action> {
        let span = unit.route.span;
        Ok(match a {
            RouteAction::Let { .. } => unreachable!("lets are checked in `actions`"),
            RouteAction::Conditional {
                condition,
                then_actions,
                else_actions,
            } => {
                self.v20 = true;
                let cond = self.check_against(condition, &Ty::BOOL);
                self.v20 = false;
                let cond = cond?;
                // A `var` captured in a branch stays visible after the `if`
                // (zero when the branch did not run; V25 keeps names unique).
                let t = self.block(unit, then_actions)?;
                let f = self.block(unit, else_actions)?;
                let mut caps = Vec::new();
                branch_captures(&t, &mut caps);
                branch_captures(&f, &mut caps);
                for id in caps {
                    if !self.scope.iter().any(|s| s.id == id) {
                        let b = &self.bindings[id.0 as usize];
                        self.scope.push(super::Scoped { name: b.name.clone(), id });
                    }
                }
                Action::If(cond, t, f)
            }
            RouteAction::Return { values } => {
                let Some(result) = unit.result else {
                    if values.is_empty() {
                        return Ok(Action::Return(Vec::new()));
                    }
                    return Err(fail(span, "V42", "return value without a result type".into()));
                };
                let values = match (values.as_slice(), result) {
                    ([v], t) => vec![self.check_result(v, t)?],
                    (vs, Ty::Tuple(ts)) if vs.len() == ts.len() => vs
                        .iter()
                        .zip(ts)
                        .map(|(v, t)| self.check_against(v, t))
                        .collect::<R<_>>()?,
                    _ => return Err(fail(span, "V67", "return arity differs from the result type".into())),
                };
                Action::Return(values)
            }
            RouteAction::OnRevert { action, throw } => {
                // The throw first: its arguments are evaluated on the failure
                // path, where a `var` capture of the call has no value, so the
                // capture is not in scope for them.
                let Action::Throw(on) = self.action(unit, throw)? else {
                    unreachable!("the grammar puts a throw after `on revert`")
                };
                let refuse = |why: String| fail(span, "E34", format!("`on revert`: {why}"));
                let private = |target: &MessageTarget, message: &str| match target {
                    MessageTarget::Entity(e) => self
                        .program
                        .entities
                        .iter()
                        .find(|x| x.name == *e)
                        .and_then(|x| x.routes.iter().find(|r| r.name == message))
                        .is_some_and(|r| r.is_private),
                    _ => false,
                };
                match self.action(unit, action)? {
                    Action::Send { message: Some(message), args, dest, value, data, .. } => {
                        if let MessageTarget::Untyped = message.1 {
                            return Err(refuse(format!(
                                "the receiver of `{}` has no declared type, so its reply cannot be checked",
                                message.0
                            )));
                        }
                        if private(&message.1, &message.0) {
                            return Err(refuse(format!("`{}` is private: an internal call has no revert to remap", message.0)));
                        }
                        Action::Send { message: Some(message), args, dest, value, data, on_revert: Some(on) }
                    }
                    Action::Capture { binding, message, target, args, dest, value, .. } => {
                        if private(&target, &message) {
                            return Err(refuse(format!("`{message}` is private: an internal call has no revert to remap")));
                        }
                        let ty = &self.bindings[binding.0 as usize].ty;
                        if !remappable_reply(ty) {
                            return Err(refuse(format!(
                                "the reply of `{message}` has type `{ty}`; only a static scalar reply (bool, an integer, an address, bytesN) is checked"
                            )));
                        }
                        Action::Capture { binding, message, target, args, dest, value, on_revert: Some(on) }
                    }
                    _ => return Err(refuse("only a typed message send `msg(args) ~> dest` can be remapped".into())),
                }
            }
            RouteAction::Throw { error_code } => Action::Throw(ThrowTarget::Code(*error_code)),
            RouteAction::ThrowCustom { name, args } => {
                Action::Throw(self.custom_throw(span, name, args)?)
            }
            RouteAction::Emit { event_name, args } => {
                let decl = unit
                    .entity
                    .events
                    .iter()
                    .chain(&self.program.events)
                    .find(|e| e.name == *event_name)
                    .ok_or_else(|| fail(span, "V34", format!("unknown event `{event_name}`")))?;
                let types = decl.params.iter().map(|p| p.ty.clone()).collect::<Vec<_>>();
                let args = self.args(span, event_name, &types, args)?;
                Action::Emit {
                    event: event_name.clone(),
                    args,
                }
            }
            RouteAction::Send {
                message,
                args,
                dest,
                send_options,
            } => {
                let dest = self.check_dest(dest)?;
                let (value, data) = self.send_options(send_options.as_ref())?;
                match message {
                    None => {
                        if !args.is_empty() {
                            return Err(fail(span, "Y04", "a value transfer takes no arguments".into()));
                        }
                        Action::Send {
                            message: None,
                            args: Vec::new(),
                            dest,
                            value,
                            data,
                            on_revert: None,
                        }
                    }
                    Some(m) => {
                        let (target, params, _) = self.message(span, m, &dest)?;
                        let args = match params {
                            Some(ps) => self.typed_args(span, m, &ps, args)?,
                            None => args
                                .iter()
                                .map(|a| self.infer_settled(a))
                                .collect::<R<_>>()?,
                        };
                        Action::Send {
                            message: Some((m.clone(), target)),
                            args,
                            dest,
                            value,
                            data: None,
                            on_revert: None,
                        }
                    }
                }
            }
            RouteAction::VarCall {
                name,
                message,
                args,
                dest,
                send_options,
            } => {
                let dest = self.check_dest(dest)?;
                let value = self.send_value(send_options.as_ref())?;
                let (target, params, result) = self.message(span, message, &dest)?;
                let (Some(params), Some(result)) = (params, result) else {
                    return Err(fail(
                        span,
                        "Y02",
                        format!("the result type of `{message}` is not known here"),
                    ));
                };
                let args = self.typed_args(span, message, &params, args)?;
                let binding = self.bind(name, result.clone());
                Action::Capture {
                    binding,
                    message: message.clone(),
                    target,
                    args,
                    dest,
                    value,
                    on_revert: None,
                }
            }
            RouteAction::Deploy {
                entity,
                send_options,
                constructor_args,
            } => {
                let decl = self
                    .program
                    .entities
                    .iter()
                    .find(|e| e.name == *entity)
                    .ok_or_else(|| fail(span, "V32", format!("unknown entity `{entity}`")))?;
                let mut params = self
                    .identity_types(entity)
                    .map_err(|m| fail(span, "Y02", m))?;
                params.extend(self.route_params(entity, decl.routes.iter().find(|r| is_init_route(r)))?);
                let value = self.send_value(send_options.as_ref())?;
                let args = self.typed_args(span, entity, &params, constructor_args)?;
                Action::Deploy {
                    entity: entity.clone(),
                    args,
                    value,
                }
            }
            RouteAction::CallRoute { name, args } => {
                let target = unit
                    .entity
                    .routes
                    .iter()
                    .find(|r| r.name == *name)
                    .ok_or_else(|| fail(span, "Y02", format!("unknown route `{name}`")))?;
                let params = self.route_params(&unit.entity.name, Some(target))?;
                Action::CallRoute {
                    name: name.clone(),
                    args: self.typed_args(span, name, &params, args)?,
                }
            }
            RouteAction::For { pattern, iter, body } => {
                let (it, elem) = self.iterable(iter)?;
                let depth = self.scope.len();
                let binder = self.binder(pattern, &elem, iter.id)?;
                let body = self.actions(unit, body);
                self.scope.truncate(depth);
                Action::For(binder, it, body?)
            }
            RouteAction::Effect { namespace, name, args }
                if namespace == "evm" && UpgradeKind::of(name).is_some() && args.len() == 2 =>
            {
                let kind = UpgradeKind::of(name).expect("matched above");
                let operand_ty = match kind {
                    UpgradeKind::To => Ty::Scalar(Scalar::BytesN(32)),
                    UpgradeKind::ToAndCall => Ty::Scalar(Scalar::Bytes),
                };
                let target = self.check_against(&args[0], &Ty::Scalar(Scalar::Address))?;
                let operand = self.check_against(&args[1], &operand_ty)?;
                Action::Upgrade { kind, target, operand }
            }
            RouteAction::Effect { namespace, name, args } => {
                let args: Vec<String> = args.iter().map(crate::pretty::fmt_expr).collect();
                Action::PlatformEffect(format!("{namespace}::{name}({})", args.join(", ")))
            }
            RouteAction::UpdateCode { .. } => Action::Note("updateCode not supported on this target".into()),
            RouteAction::Rescue { .. } => unreachable!("the selection rule leaves these routes unselected"),
        })
    }

    fn check_dest(&mut self, dest: &Expr) -> R<TExpr> {
        let d = self.infer_settled(dest)?;
        match &d.ty {
            Ty::Scalar(Scalar::Address) | Ty::TypedAddress(_) => Ok(d),
            other => Err(self.error("Y01", dest.id, format!("a send destination is an address, not `{other}`"))),
        }
    }

    fn send_value(&mut self, options: Option<&Expr>) -> R<Option<TExpr>> {
        Ok(self.send_options(options)?.0)
    }

    /// `with { value: v, data: d }`, each checked in source order. E16 admits
    /// `data` / `payload` only on a value transfer.
    fn send_options(&mut self, options: Option<&Expr>) -> R<(Option<TExpr>, Option<TExpr>)> {
        let Some(options) = options else {
            return Ok((None, None));
        };
        let crate::ast::ExprKind::RecordConstruct(_, fields) = &options.kind else {
            unreachable!("the selection rule admits only `{{ value: .., data: .. }}`")
        };
        let (mut value, mut data) = (None, None);
        for (name, e) in fields {
            if name == "value" {
                value = Some(self.check_against(e, &Ty::U256)?);
            } else {
                data = Some(self.check_against(e, &Ty::Scalar(Scalar::Bytes))?);
            }
        }
        Ok((value, data))
    }

    /// The receiving route of `message` sent to `dest`: its target, parameter
    /// types and result type, when the receiver is known statically.
    fn message(
        &self,
        span: Span,
        message: &str,
        dest: &TExpr,
    ) -> R<(MessageTarget, Option<Vec<Ty>>, Option<Ty>)> {
        let receiver = match &dest.ty {
            Ty::TypedAddress(e) => Some(e.clone()),
            _ => {
                let mut externs = self
                    .program
                    .extern_entities
                    .iter()
                    .filter(|x| x.routes.iter().any(|r| r.name == message));
                match (externs.next(), externs.next()) {
                    (Some(x), None) => Some(x.name.clone()),
                    _ => None,
                }
            }
        };
        let Some(receiver) = receiver else {
            return Ok((MessageTarget::Untyped, None, None));
        };
        let scope = if self.program.entities.iter().any(|e| e.name == receiver) {
            DeclarationScope::Entity(receiver.clone())
        } else {
            DeclarationScope::Program
        };
        let types = crate::ir::scoped_types::ScopedTypes::new(self.program, scope);
        let resolve = |t: &Type| {
            types
                .resolve(t)
                .ok_or_else(|| fail(span, "Y02", format!("unknown type in `{receiver}.{message}`")))
        };
        if let Some(e) = self.program.entities.iter().find(|e| e.name == receiver) {
            let r = e
                .routes
                .iter()
                .find(|r| r.name == message)
                .ok_or_else(|| fail(span, "Y02", format!("`{receiver}` has no route `{message}`")))?;
            let params = r.params.iter().map(|p| resolve(&p.ty)).collect::<R<_>>()?;
            let result = r.return_type.as_ref().map(resolve).transpose()?;
            return Ok((MessageTarget::Entity(receiver), Some(params), result));
        }
        if let Some(x) = self.program.extern_entities.iter().find(|x| x.name == receiver) {
            let r = x
                .routes
                .iter()
                .find(|r| r.name == message)
                .ok_or_else(|| fail(span, "Y02", format!("`{receiver}` has no route `{message}`")))?;
            let params = r.params.iter().map(|p| resolve(&p.ty)).collect::<R<_>>()?;
            let result = r.return_type.as_ref().map(resolve).transpose()?;
            return Ok((MessageTarget::Extern(receiver), Some(params), result));
        }
        Err(fail(span, "E22", format!("`{receiver}` is not an entity of the program")))
    }

    fn route_params(&self, entity: &str, route: Option<&Route>) -> R<Vec<Ty>> {
        let Some(route) = route else {
            return Ok(Vec::new());
        };
        let types = crate::ir::scoped_types::ScopedTypes::new(
            self.program,
            DeclarationScope::Entity(entity.to_owned()),
        );
        route
            .params
            .iter()
            .map(|p| {
                types.resolve(&p.ty).ok_or_else(|| {
                    fail(route.span, "Y02", format!("unknown type of `{entity}.{}` parameter `{}`", route.name, p.name))
                })
            })
            .collect()
    }

    fn typed_args(&mut self, span: Span, what: &str, params: &[Ty], args: &[Expr]) -> R<Vec<TExpr>> {
        if params.len() != args.len() {
            return Err(fail(span, "Y04", format!("`{what}` takes {} arguments", params.len())));
        }
        args.iter()
            .zip(params)
            .map(|(a, p)| self.check_against(a, p))
            .collect()
    }

    /// Arguments against source-level parameter types, in the current scope.
    fn args(&mut self, span: Span, what: &str, types: &[Type], args: &[Expr]) -> R<Vec<TExpr>> {
        let params = types
            .iter()
            .map(|t| {
                self.types
                    .resolve(t)
                    .ok_or_else(|| fail(span, "Y02", format!("unknown parameter type of `{what}`")))
            })
            .collect::<R<Vec<_>>>()?;
        self.typed_args(span, what, &params, args)
    }

    fn error_decl(&self, name: &str) -> Option<&ErrorDecl> {
        let entity = self.route.as_ref().map(|r| r.entity);
        entity
            .into_iter()
            .flat_map(|e| e.errors.iter())
            .chain(&self.program.errors)
            .find(|e| e.name == name)
    }

    fn custom_throw(&mut self, span: Span, name: &str, args: &[Expr]) -> R<ThrowTarget> {
        let types = self
            .error_decl(name)
            .ok_or_else(|| fail(span, "V38", format!("unknown error `{name}`")))?
            .params
            .iter()
            .map(|p| p.ty.clone())
            .collect::<Vec<_>>();
        Ok(ThrowTarget::Custom {
            name: name.to_owned(),
            args: self.args(span, name, &types, args)?,
        })
    }

    fn where_guard(&mut self, span: Span, w: &WhereClause) -> R<Guard> {
        let cond = self.check_against(&w.condition, &Ty::BOOL)?;
        let throw = match &w.error_name {
            Some(name) => self.custom_throw(span, name, &w.error_args)?,
            None => ThrowTarget::Code(w.error_code),
        };
        Ok(Guard::Where { cond, throw })
    }

    fn from_guard(&mut self, route: &Route, f: &FromClause) -> R<Guard> {
        let sender = match f.kind {
            FromClauseKind::Member => Sender::Member(f.entity_name.clone()),
            FromClauseKind::Entity => {
                let params = self
                    .identity_types(&f.entity_name)
                    .map_err(|m| fail(route.span, "Y02", m))?;
                Sender::Entity {
                    entity: f.entity_name.clone(),
                    args: self.typed_args(route.span, &f.entity_name, &params, &f.args)?,
                }
            }
        };
        let throw = match (&f.error_name, f.error_code) {
            (Some(name), _) => Some(self.custom_throw(route.span, name, &f.error_args)?),
            (None, Some(code)) => Some(ThrowTarget::Code(code)),
            (None, None) => None,
        };
        Ok(Guard::From { sender, throw })
    }
}

/// The `var`s captured directly in `actions` or in their nested action `if`s.
fn branch_captures(actions: &[Action], out: &mut Vec<crate::ir::checked::BindingId>) {
    for a in actions {
        match a {
            Action::Capture { binding, .. } if !out.contains(binding) => out.push(*binding),
            Action::If(_, t, f) => {
                branch_captures(t, out);
                branch_captures(f, out);
            }
            _ => {}
        }
    }
}

/// A reply `on revert` can check word by word: a static scalar.
fn remappable_reply(ty: &Ty) -> bool {
    use crate::ir::ty::Scalar;
    matches!(
        ty,
        Ty::Scalar(Scalar::Bool | Scalar::UInt(_) | Scalar::Int(_) | Scalar::Usize | Scalar::Address | Scalar::Pubkey | Scalar::BytesN(_))
            | Ty::TypedAddress(_)
    )
}
