// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! Specification declarations (`test`, `fuzz`, `property`, `invariant`) on the
//! checked IR (P11b-6e-2). Each specification position is checked against the
//! type its use fixes: a call argument against the parameter of the route it
//! calls, a pin against the member, `expect return` against the route's result,
//! a condition against `bool`. Names are the declaration's `let`s, parameters,
//! peers and the subject's members; a member read is the observed state of the
//! contract at that step (`TExprKind::Observed`).

use std::collections::HashMap;

use super::{Checker, RouteScope, R};
use crate::analysis::builtin_registry::context_field_ty;
use crate::ast::{
    is_init_route, Entity, Expr, ExprKind, InstanceArg, PathSegment, Program, Route, TestStep,
};
use crate::ir::checked::{Binder, CheckError, CheckedSpec, CheckedSpecs, TExpr};
use crate::ir::scoped_types::ScopedTypes;
use crate::ir::ty::{DeclarationScope, NominalKind, Ty};
use crate::target::Domain;

/// Every specification declaration of `program`, checked for `domain`.
pub fn check_specs(program: &Program, domain: Domain) -> CheckedSpecs {
    // Properties first: a test or fuzz derived from one takes its `let` types.
    let mut property_lets = HashMap::new();
    let properties: Vec<_> = program
        .properties
        .iter()
        .map(|p| {
            let owner = format!("property \"{}\"", p.name);
            let mut s = Spec::new(program, domain, owner.clone(), Some(&p.entity_name));
            let result = s.property(p).and_then(|()| s.close());
            property_lets.extend(std::mem::take(&mut s.used_lets));
            result.map(|()| s.finish()).map_err(|e| CheckError { owner, ..e })
        })
        .collect();
    let mut results: Vec<Result<CheckedSpec, CheckError>> = Vec::new();
    let run = |owner: String, subject: Option<&str>, f: &mut dyn FnMut(&mut Spec) -> R<()>| {
        let mut s = Spec::new(program, domain, owner.clone(), subject);
        s.property_lets = Some(&property_lets);
        let result = f(&mut s).and_then(|()| s.close());
        result.map(|()| s.finish()).map_err(|e| CheckError { owner, ..e })
    };
    for t in &program.tests {
        results.push(run(format!("test \"{}\"", t.name), Some(&t.entity_name), &mut |s| {
            s.pins(None, &t.init_state)?;
            s.steps(&t.body)
        }));
    }
    for f in &program.fuzz_tests {
        results.push(run(format!("fuzz \"{}\"", f.name), Some(&f.entity_name), &mut |s| {
            s.params(&f.params)?;
            s.pins(None, &f.init_state)?;
            s.steps(&f.body)
        }));
    }
    results.extend(properties);
    for iv in &program.invariants {
        let subject = match iv.instances.as_slice() {
            [only] => Some(only.entity.as_str()),
            _ => None,
        };
        results.push(run(format!("invariant \"{}\"", iv.name), subject, &mut |s| {
            for inst in &iv.instances {
                s.peer(&inst.name, &inst.entity);
            }
            for inst in &iv.instances {
                s.pins(Some(&inst.entity), &inst.init)?;
            }
            if let [only] = iv.instances.as_slice() {
                for args in &iv.constructions {
                    s.init_args(&only.entity, args)?;
                }
            }
            for e in iv.senders.iter().chain(&iv.deploy).chain(&iv.exclude_senders) {
                s.against(e, &Ty::Scalar(crate::ir::ty::Scalar::Address))?;
            }
            s.context(&iv.context.entries)?;
            for b in &iv.track {
                s.let_(&b.name, None, &b.value)?;
            }
            for q in &iv.derived {
                let params = q.params.iter().map(|p| s.resolve(&p.ty, None)).collect::<R<Vec<_>>>()?;
                let ret = s.resolve(&q.return_type, None)?;
                s.c.spec_queries.insert(q.name.clone(), (params, ret));
            }
            for q in &iv.derived {
                let depth = s.c.scope.len();
                s.params(&q.params)?;
                s.steps(&q.body)?;
                let ret = s.resolve(&q.return_type, None)?;
                s.against(&q.return_value, &ret)?;
                s.c.scope.truncate(depth);
            }
            for a in &iv.actions {
                let depth = s.c.scope.len();
                s.params(&a.params)?;
                s.steps(&a.body)?;
                s.c.scope.truncate(depth);
            }
            s.c.action_params = iv.actions.iter().flat_map(|a| a.params.iter().map(|p| p.name.clone())).collect();
            for check in &iv.checks {
                s.against(check, &Ty::BOOL)?;
            }
            s.c.action_params.clear();
            Ok(())
        }));
    }
    let mut out = CheckedSpecs::default();
    for r in results {
        match r {
            Ok(spec) => out.specs.push(spec),
            Err(e) => out.errors.push(e),
        }
    }
    out
}

struct Spec<'a> {
    c: Checker<'a>,
    owner: String,
    subject: Option<&'a Entity>,
    exprs: HashMap<crate::ast::ExprId, TExpr>,
    unchecked: Vec<(crate::ast::ExprId, &'static str)>,
    /// Literal `let`s still waiting for a use to fix their type.
    open_lets: Vec<(Binder, crate::ast::ExprId)>,
    /// The types uses gave this declaration's literal `let`s, by the `let`
    /// value's id.
    used_lets: HashMap<crate::ast::ExprId, Ty>,
    /// [`Self::used_lets`] of the program's properties. A derived test or fuzz
    /// shares its property's `let` values but not all of their uses (a test
    /// drops the `assume`s), and its `let`s keep the property's types.
    property_lets: Option<&'a HashMap<crate::ast::ExprId, Ty>>,
    /// Map-literal pins, typed once the body's `let`s are in scope.
    map_pins: Vec<(Expr, Ty)>,
    map_keys: HashMap<(crate::ast::ExprId, String), TExpr>,
    empty_map_pins: std::collections::HashSet<crate::ast::ExprId>,
}

fn fail(e: &Expr, code: &'static str, message: String) -> CheckError {
    CheckError {
        code,
        owner: String::new(),
        span: e.id.span(),
        message,
    }
}

impl<'a> Spec<'a> {
    fn new(program: &'a Program, domain: Domain, owner: String, subject: Option<&str>) -> Self {
        let subject = subject.and_then(|n| program.entities.iter().find(|e| e.name == n));
        let scope = match subject {
            Some(e) => DeclarationScope::Entity(e.name.clone()),
            None => DeclarationScope::Program,
        };
        let mut c = Checker::new(program, domain, scope, None);
        if let Some(entity) = subject {
            let members = entity
                .members
                .iter()
                .filter_map(|m| Some((m.name.clone(), c.types.resolve(&m.ty)?)))
                .collect();
            c.route = Some(RouteScope { entity, members });
        }
        c.spec_peers = Some(HashMap::new());
        Spec { c, owner, subject, exprs: HashMap::new(), unchecked: Vec::new(), open_lets: Vec::new(), used_lets: HashMap::new(), property_lets: None, map_pins: Vec::new(), map_keys: HashMap::new(), empty_map_pins: Default::default() }
    }

    fn finish(self) -> CheckedSpec {
        CheckedSpec {
            owner: self.owner,
            subject: self.subject.map(|e| e.name.clone()),
            exprs: self.exprs,
            unchecked: self.unchecked,
            map_keys: self.map_keys,
            empty_map_pins: self.empty_map_pins,
            bindings: self.c.bindings,
        }
    }

    /// Checks the map pins from `from` on in the scope reached so far. A key
    /// may name a `let`, but the pin is written before the first `call`, so a
    /// `let` in `later` does not exist yet.
    fn close_map_pins(&mut self, from: usize, later: &[TestStep]) -> R<()> {
        while self.map_pins.len() > from {
            let (e, ty) = self.map_pins.pop().unwrap();
            let (ExprKind::RecordConstruct(_, pairs), Ty::Map(k, v)) = (&e.kind, &ty) else { unreachable!() };
            for (key, value) in pairs {
                let key_expr = crate::ast::decode_test_map_key(key);
                // A decoded key has no source span of its own: errors point at the literal.
                let t = self.c.check_result(&key_expr, k).map_err(|err| {
                    let late = err.code == "Y02" && later.iter().any(|s| matches!(s, TestStep::Let { name, .. } if name == key));
                    let message = if late {
                        format!("map key `{key}`: the pin is written before the first `call`, so its `let` must come before that call")
                    } else {
                        err.message.clone()
                    };
                    CheckError { span: err.span.or(e.id.span()), message, ..err }
                })?;
                self.map_keys.insert((e.id, key.clone()), t);
                self.against(value, v)?;
            }
        }
        Ok(())
    }

    /// Literal `let`s no use typed keep their literal type.
    fn close(&mut self) -> R<()> {
        self.close_map_pins(0, &[])?;
        for (binder, at) in std::mem::take(&mut self.open_lets) {
            if let Binder::Bind(id) = &binder {
                if let Some(ty) = self.c.settled.borrow().get(id) {
                    self.used_lets.insert(at, ty.clone());
                }
            }
            if let Some(value) = self.exprs.remove(&at) {
                let value = self.c.close_let(&binder, value)?;
                self.exprs.insert(at, value);
            }
        }
        Ok(())
    }

    fn entity(&self, name: &str) -> Option<&'a Entity> {
        self.c.program.entities.iter().find(|e| e.name == name)
    }

    /// A declared type, resolved in `entity`'s scope (the subject's when `None`).
    fn resolve(&self, ty: &crate::ast::Type, entity: Option<&str>) -> R<Ty> {
        let scope = match entity.or(self.subject.map(|e| e.name.as_str())) {
            Some(e) => DeclarationScope::Entity(e.to_owned()),
            None => DeclarationScope::Program,
        };
        ScopedTypes::new(self.c.program, scope).resolve(ty).ok_or_else(|| CheckError {
            code: "Y02",
            owner: String::new(),
            span: None,
            message: format!("unknown type `{}`", crate::pretty::fmt_type(ty)),
        })
    }

    fn peer(&mut self, name: &str, entity: &str) {
        self.c.spec_peers.as_mut().unwrap().insert(name.to_owned(), entity.to_owned());
        self.c.bind(name, Ty::TypedAddress(entity.to_owned()));
    }

    fn against(&mut self, e: &Expr, ty: &Ty) -> R<()> {
        // `{ k => v, .. }` pinning a storage map: the harness writes its rows
        // after the body's `let`s, so its keys may name them; typed in `close`.
        if let (ExprKind::RecordConstruct(name, _), Ty::Map(..)) = (&e.kind, ty) {
            if name == "__HashMap" {
                self.map_pins.push((e.clone(), ty.clone()));
                return Ok(());
            }
        }
        if let Some(why) = unchecked_form(e) {
            self.unchecked.push((e.id, why));
            return Ok(());
        }
        // `{}` pinning a storage map is the empty map the member starts as:
        // the harness writes nothing for it.
        if matches!(e.kind, ExprKind::EmptyCollection) && matches!(ty, Ty::Map(..)) {
            self.empty_map_pins.insert(e.id);
            return Ok(());
        }
        let t = self.c.check_result(e, ty)?;
        self.exprs.insert(e.id, t);
        Ok(())
    }

    fn infer(&mut self, e: &Expr) -> R<Option<Ty>> {
        if let Some(why) = unchecked_form(e) {
            self.unchecked.push((e.id, why));
            return Ok(None);
        }
        let t = self.c.infer_settled(e)?;
        let ty = t.ty.clone();
        self.exprs.insert(e.id, t);
        Ok(Some(ty))
    }

    fn params(&mut self, params: &[crate::ast::Param]) -> R<()> {
        for p in params {
            let ty = self.resolve(&p.ty, None)?;
            self.c.bind(&p.name, ty);
        }
        Ok(())
    }

    fn param_ty(&self, params: &[crate::ast::Param], name: &str) -> R<Option<Ty>> {
        match params.iter().find(|p| p.name == name) {
            Some(p) => self.resolve(&p.ty, None).map(Some),
            None => Ok(None),
        }
    }

    fn let_(&mut self, name: &str, ty: Option<&crate::ast::Type>, value: &Expr) -> R<()> {
        if let Some(why) = unchecked_form(value) {
            self.unchecked.push((value.id, why));
            return Ok(());
        }
        match ty {
            Some(t) => {
                let ty = self.resolve(t, None)?;
                let v = self.c.check_result(value, &ty)?;
                self.exprs.insert(value.id, v);
                self.c.bind(name, ty);
            }
            None => {
                let (binder, v) = self.c.let_binding(&crate::ast::Pattern::Ident(name.to_owned()), value)?;
                if let (Binder::Bind(id), Some(ty)) = (&binder, self.property_lets.and_then(|l| l.get(&value.id))) {
                    if self.c.pending.contains_key(id) {
                        self.c.settled.borrow_mut().insert(*id, ty.clone());
                    }
                }
                self.exprs.insert(value.id, v);
                self.open_lets.push((binder, value.id));
            }
        }
        Ok(())
    }

    /// `with { m: v }` / `init x { m: v }` pins: each value against the member
    /// of `entity` (the subject's when `None`).
    fn pins(&mut self, entity: Option<&str>, pins: &[(String, Expr)]) -> R<()> {
        let Some(target) = entity.and_then(|n| self.entity(n)).or(self.subject) else {
            for (_, e) in pins {
                self.unchecked.push((e.id, "pin without a subject"));
            }
            return Ok(());
        };
        for (name, e) in pins {
            let Some(m) = target.members.iter().find(|m| m.name == *name) else {
                return Err(fail(e, "Y02", format!("`{}` has no member `{name}`", target.name)));
            };
            let ty = self.resolve(&m.ty, Some(&target.name))?;
            self.against(e, &ty)?;
        }
        Ok(())
    }

    fn context(&mut self, entries: &[crate::ast::ContextEntry]) -> R<()> {
        for entry in entries {
            let Some(e) = &entry.value else { continue };
            // T20's aliases in a `ctx` block name the canonical fields.
            let field = match (entry.namespace.as_str(), entry.field.as_str()) {
                ("sys", "chain_id") => "chainid",
                ("sys", "blockNumber") => "block_number",
                (_, f) => f,
            };
            match context_field_ty(&entry.namespace, field, self.c.domain) {
                Some(ty) => self.against(e, &ty)?,
                None => self.unchecked.push((e.id, "context field")),
            }
        }
        Ok(())
    }

    /// The arguments of `entity`'s init route.
    fn init_args(&mut self, entity: &str, args: &[Expr]) -> R<()> {
        match self.entity(entity).and_then(|e| e.routes.iter().find(|r| is_init_route(r))) {
            Some(route) => self.route_args(entity, route, args),
            None => {
                for a in args {
                    self.infer(a)?;
                }
                Ok(())
            }
        }
    }

    fn route_args(&mut self, entity: &str, route: &Route, args: &[Expr]) -> R<()> {
        if args.len() != route.params.len() {
            let at = args.first().map(|a| a.id.span()).unwrap_or(None);
            return Err(CheckError {
                code: "Y04",
                owner: String::new(),
                span: at,
                message: format!("`{entity}::{}` takes {} arguments, got {}", route.name, route.params.len(), args.len()),
            });
        }
        for (a, p) in args.iter().zip(&route.params) {
            let ty = self.resolve(&p.ty, Some(entity))?;
            self.against(a, &ty)?;
        }
        Ok(())
    }

    /// The type a lens path reaches from `ty`, checking its index keys.
    fn lens(&mut self, mut ty: Ty, path: &[PathSegment], at: &Expr) -> R<Ty> {
        for seg in path {
            ty = match (seg, &ty) {
                (PathSegment::Field(f), Ty::Nominal(id)) if id.kind == NominalKind::Record => {
                    let fields = self.c.types.record_fields(id).unwrap_or_default();
                    fields
                        .into_iter()
                        .find(|(n, _)| n == f)
                        .map(|(_, t)| t)
                        .ok_or_else(|| fail(at, "Y02", format!("no field `{f}` on `{ty}`")))?
                }
                (PathSegment::TupleIndex(i), Ty::Tuple(ts)) => {
                    ts.get(*i).cloned().ok_or_else(|| fail(at, "Y02", format!("tuple index {i} out of range")))?
                }
                (PathSegment::Index(k), Ty::Map(key, value)) => {
                    let (key, value) = (*key.clone(), *value.clone());
                    self.against(k, &key)?;
                    value
                }
                // A lens length reads the `mLength()` getter (`uint256`) on
                // EVM and `(xs.length : Cambrian.U256)` on Lean.
                (PathSegment::Field(f), Ty::Vec(_)) if f == "len" || f == "length" => Ty::U256,
                (PathSegment::Index(k), Ty::Vec(elem)) => {
                    let elem = *elem.clone();
                    self.against(k, &Ty::Scalar(crate::ir::ty::Scalar::Usize))?;
                    elem
                }
                _ => return Err(fail(at, "Y02", format!("the path does not apply to `{ty}`"))),
            };
        }
        Ok(ty)
    }

    /// An `expect effects` element: a send's destination is an address and its
    /// arguments take the resolved message's parameter types (X02 refuses an
    /// unresolvable message); a deploy's arguments are the identity values,
    /// then the init route's arguments.
    fn effect(&mut self, effect: &crate::ast::TestEffect) -> R<()> {
        use crate::analysis::send_target::{effect_message, EffectMessage};
        use crate::ast::TestEffect;
        let program = self.c.program;
        match effect {
            TestEffect::Send { message, args, dest, send_options } => {
                self.against(dest, &Ty::Scalar(crate::ir::ty::Scalar::Address))?;
                let target = message.as_deref().map(|m| effect_message(program, dest, m, args.len()));
                match target {
                    Some(Ok(target)) => {
                        let scope = match &target {
                            EffectMessage::Entity(e, _) => Some(e.name.clone()),
                            EffectMessage::Extern(..) => None,
                        };
                        for (a, ty) in args.iter().zip(target.param_types()) {
                            let ty = self.resolve(&ty, scope.as_deref())?;
                            self.against(a, &ty)?;
                        }
                    }
                    _ => args.iter().for_each(|a| self.unchecked.push((a.id, "effect message"))),
                }
                if let Some(o) = send_options {
                    self.unchecked.push((o.id, "send options"));
                }
            }
            TestEffect::Deploy { entity, args, send_options } => {
                let types = self.entity(entity).map(|e| {
                    e.members
                        .iter()
                        .filter(|m| m.is_identity)
                        .map(|m| m.ty.clone())
                        .chain(e.routes.iter().find(|r| is_init_route(r)).into_iter().flat_map(|r| r.params.iter().map(|p| p.ty.clone())))
                        .collect::<Vec<_>>()
                });
                match types {
                    Some(types) if types.len() == args.len() => {
                        for (a, ty) in args.iter().zip(types) {
                            let ty = self.resolve(&ty, Some(entity))?;
                            self.against(a, &ty)?;
                        }
                    }
                    _ => args.iter().for_each(|a| self.unchecked.push((a.id, "effect deploy"))),
                }
                if let Some(o) = send_options {
                    self.unchecked.push((o.id, "send options"));
                }
            }
            TestEffect::PlatformEffect { args, .. } => {
                args.iter().for_each(|a| self.unchecked.push((a.id, "platform effect")));
            }
        }
        Ok(())
    }

    fn property(&mut self, p: &crate::ast::PropertyDecl) -> R<()> {
        self.params(&p.params)?;
        self.pins(None, &p.init_state)?;
        self.context(&p.context.entries)?;
        for inst in &p.instances {
            for (name, arg) in &inst.bindings {
                let Some(ty) = self.param_ty(&p.params, name)? else { continue };
                match arg {
                    InstanceArg::Concrete(e) => self.against(e, &ty)?,
                    InstanceArg::Range { lo, hi, .. } => {
                        self.against(lo, &ty)?;
                        self.against(hi, &ty)?;
                    }
                }
            }
            self.pins(None, &inst.init_state)?;
        }
        self.steps(&p.body)
    }

    fn steps(&mut self, steps: &[TestStep]) -> R<()> {
        // The return type of the last `call`, which `result` and `expect return` read.
        let mut last: Option<Option<Ty>> = None;
        // The entity whose route the last `call` ran, which `expect throw` reads.
        let mut last_callee: Option<String> = None;
        for (at, step) in steps.iter().enumerate() {
            match step {
                TestStep::SetContext { namespace, fields } => {
                    for (field, e) in fields {
                        // The `sys { .. }` step also takes the spellings the
                        // Foundry harness rolls the block with.
                        let field = match (namespace.as_str(), field.as_str()) {
                            ("sys", "blockNumber" | "logicaltime" | "number") => "block_number",
                            ("sys", "chainId" | "chain_id") => "chainid",
                            _ => field.as_str(),
                        };
                        match context_field_ty(namespace, field, self.c.domain) {
                            Some(ty) => self.against(e, &ty)?,
                            None => self.unchecked.push((e.id, "context field")),
                        }
                    }
                }
                TestStep::SetRegistry { code_hash, code_depth, wasm_hash, .. } => {
                    for e in [code_hash, code_depth, wasm_hash] {
                        self.unchecked.push((e.id, "registry"));
                    }
                }
                TestStep::Let { name, ty, value } => self.let_(name, ty.as_ref(), value)?,
                TestStep::Call { target, route, args } => {
                    self.close_map_pins(0, &steps[at + 1..])?;
                    let entity_name = match target {
                        Some(peer) => self.c.spec_peers.as_ref().unwrap().get(peer).cloned(),
                        None => self.subject.map(|e| e.name.clone()),
                    };
                    let callee = entity_name
                        .as_deref()
                        .and_then(|n| self.entity(n))
                        .and_then(|e| e.routes.iter().find(|r| r.name == *route).map(|r| (e, r)));
                    match callee {
                        Some((entity, r)) => {
                            last_callee = Some(entity.name.clone());
                            self.route_args(&entity.name, r, args)?;
                            let ret = match &r.return_type {
                                Some(t) => Some(self.resolve(t, Some(&entity.name))?),
                                None => None,
                            };
                            last = Some(ret);
                        }
                        None => {
                            for a in args {
                                self.unchecked.push((a.id, "call of an unknown route"));
                            }
                            last = Some(None);
                        }
                    }
                }
                TestStep::DeployPeer { binding, entity, args, init_state } => {
                    last_callee = Some(entity.clone());
                    self.init_args(entity, args)?;
                    let open = self.map_pins.len();
                    self.pins(Some(entity), init_state)?;
                    self.close_map_pins(open, &steps[at + 1..])?;
                    self.peer(binding, entity);
                }
                TestStep::ExpectState { fields } => {
                    for (path, e) in fields {
                        let Some((PathSegment::Field(member), rest)) = path.split_first() else {
                            self.unchecked.push((e.id, "state path"));
                            continue;
                        };
                        let Some(ty) = self.c.member_ty(member) else {
                            return Err(fail(e, "Y02", format!("the subject has no member `{member}`")));
                        };
                        let ty = self.lens(ty, rest, e)?;
                        self.against(e, &ty)?;
                    }
                }
                TestStep::ExpectThrow { target } => match target {
                    crate::ast::ExpectThrowRef::Custom { name, args } => {
                        let callee = last_callee.as_deref().and_then(|n| self.entity(n));
                        let local = callee.and_then(|e| e.errors.iter().find(|d| d.name == *name));
                        let decl = local.or_else(|| self.c.program.errors.iter().find(|d| d.name == *name));
                        let scope = local.and(last_callee.clone());
                        match decl {
                            Some(d) if d.params.len() == args.len() => {
                                for (a, p) in args.iter().zip(&d.params) {
                                    let ty = self.resolve(&p.ty, scope.as_deref())?;
                                    self.against(a, &ty)?;
                                }
                            }
                            _ => args.iter().for_each(|a| self.unchecked.push((a.id, "error"))),
                        }
                    }
                    crate::ast::ExpectThrowRef::Panic(code) => self.against(code, &Ty::U256)?,
                    _ => {}
                },
                TestStep::ExpectReturn { value } => match &last {
                    Some(Some(ty)) => {
                        let ty = ty.clone();
                        self.against(value, &ty)?
                    }
                    _ => self.unchecked.push((value.id, "no call result")),
                },
                TestStep::ExpectReturnTuple { values } => match &last {
                    Some(Some(Ty::Tuple(ts))) if ts.len() == values.len() => {
                        for (v, t) in values.iter().zip(ts.clone()) {
                            self.against(v, &t)?;
                        }
                    }
                    Some(Some(ty)) if !values.is_empty() => {
                        return Err(fail(
                            &values[0],
                            "Y01",
                            format!("`expect return` lists {} values, but the call returns `{ty}`", values.len()),
                        ));
                    }
                    _ => values.iter().for_each(|v| self.unchecked.push((v.id, "no tuple result"))),
                },
                TestStep::ExpectReturnLens { path, value } => match &last {
                    Some(Some(ty)) => {
                        let ty = self.lens(ty.clone(), path, value)?;
                        self.against(value, &ty)?;
                    }
                    _ => self.unchecked.push((value.id, "no call result")),
                },
                TestStep::ExpectPred { cond } => {
                    // The implicit `result` is scoped to this predicate only
                    // (T38): it must not shadow a `let` in later steps.
                    let depth = self.c.scope.len();
                    if let Some(Some(ty)) = &last {
                        self.c.bind(crate::ast::EXPECT_RESULT_NAME, ty.clone());
                    }
                    let checked = self.against(cond, &Ty::BOOL);
                    self.c.scope.truncate(depth);
                    checked?
                }
                TestStep::ExpectEffects { elements } => {
                    for el in elements {
                        if let crate::ast::TestEffectElement::Effect(effect) = el {
                            self.effect(effect)?;
                        }
                    }
                }
                TestStep::ExpectEmit { event_name, args } => {
                    let decl = self
                        .subject
                        .and_then(|e| e.events.iter().find(|ev| ev.name == *event_name))
                        .or_else(|| self.c.program.events.iter().find(|ev| ev.name == *event_name));
                    match decl {
                        Some(ev) if ev.params.len() == args.len() => {
                            for (a, p) in args.iter().zip(&ev.params) {
                                let ty = self.resolve(&p.ty, None)?;
                                self.against(a, &ty)?;
                            }
                        }
                        _ => args.iter().for_each(|a| self.unchecked.push((a.id, "event"))),
                    }
                }
                TestStep::Assume { cond } | TestStep::SkipIf { cond } => self.against(cond, &Ty::BOOL)?,
                TestStep::Bound { var, lo, hi, .. } => {
                    let ty = self.c.lookup(var).map(|s| self.c.bindings[s.id.0 as usize].ty.clone());
                    match ty {
                        Some(ty) => {
                            self.against(lo, &ty)?;
                            self.against(hi, &ty)?;
                        }
                        None => {
                            self.unchecked.push((lo.id, "bound of an unknown name"));
                            self.unchecked.push((hi.id, "bound of an unknown name"));
                        }
                    }
                }
                TestStep::AdvanceTime { secs } => self.against(secs, &Ty::U256)?,
            }
        }
        Ok(())
    }
}

/// Forms the specification checker does not type yet, with the reason; 6e-3 and
/// 6e-4 must lower or refuse each before the legacy test printers go.
fn unchecked_form(e: &Expr) -> Option<&'static str> {
    let mut why = None;
    let mut probe = e.clone();
    crate::ast::map_expr(&mut probe, &mut |x| {
        let r = match &x.kind {
            ExprKind::RecordConstruct(name, _) if name == "__HashMap" => Some("map literal"),
            ExprKind::Encode { .. } => Some("cam_encode"),
            ExprKind::AddressOf { with_params, .. } if !with_params.is_empty() => Some("address_of"),
            _ => None,
        };
        if why.is_none() {
            why = r;
        }
    });
    why
}

