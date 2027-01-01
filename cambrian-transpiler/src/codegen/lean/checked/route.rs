// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! A `CheckedRoute` body as one `do` block over the world.
//!
//! Per phase: a fresh read of the entry state `s₀`, the phase guards, the
//! commit (the member transforms over `s₀`, written to the world), then the
//! actions. A plain member read is `s₀.m`, `^m` reads the committed `s`
//! (C28). Nothing is read back or written back around a call (C29).

use std::collections::HashSet;

use crate::ast::{Entity, Program};
use crate::ir::checked::{
    action_exprs, Action, CheckedPhase, CheckedRoute, Guard, MessageTarget, Sender, StateVersion, TExpr, TExprKind, ThrowTarget,
};

use super::super::core::types::lean_decl_ident;
use super::super::evm::world::{call_ctor_name, deploy_ctor_name};
use super::expr::{Env, Printer, COMMITTED, ENTRY, R};

/// What the route printer takes from the AST side: names, the fail-mode
/// fact, and the member transform terms of each phase.
pub(crate) struct RouteShell<'a> {
    pub program: &'a Program,
    pub ast_entity: &'a Entity,
    pub entity: &'a str,
    /// `w.storage.<field> inst` and `Cambrian.Generated.World.with<entity>`.
    pub field: String,
    pub identity: Vec<String>,
    pub fail: bool,
    pub has_result: bool,
    pub nat: bool,
    pub overflow_panic: bool,
    pub failing_pures: &'a HashSet<String>,
    /// The constructor's deployment-authority guard, which replaces its
    /// `from` clauses.
    pub init_guard: Option<String>,
    /// Per checked phase: the transform term over `s` and whether it is a
    /// `RouteResult`; `None` when the phase commits nothing.
    pub transforms: Vec<Option<(String, bool)>>,
    /// An init route Solidity runs inline in the constructor (see `Env`).
    pub inline_init: bool,
}

struct Body<'e, 'a> {
    env: &'e Env<'a>,
    shell: &'e RouteShell<'a>,
    lines: Vec<String>,
    depth: usize,
    /// The body binds or throws a failure.
    fails: bool,
    fresh: usize,
    /// `var`s captured inside an action `if`, declared `mut` up front.
    predeclared: Vec<crate::ir::checked::BindingId>,
}

/// The route body (without the signature), or why the route stays on the
/// legacy printer.
pub(crate) fn print_route_body(shell: &RouteShell<'_>, route: &CheckedRoute) -> R<String> {
    if route.phases.len() != shell.transforms.len() {
        return Err("phase / transform mismatch");
    }
    let env = Env {
        program: shell.program,
        entity: shell.entity,
        identity: &shell.identity,
        bindings: &route.bindings,
        nat: shell.nat,
        overflow_panic: shell.overflow_panic,
        failing_pures: shell.failing_pures,
        spec: None,
        transform: None,
        inline_init: shell.inline_init,
    };
    let mut predeclared = Vec::new();
    for phase in &route.phases {
        branch_captures(&phase.actions, false, &mut predeclared);
    }
    let mut b = Body { env: &env, shell, lines: Vec::new(), depth: 2, fails: false, fresh: 0, predeclared };
    // The EVM domain runs a call in the transaction that made it, so the
    // incoming message was created at the block time (P9). A domain with
    // asynchronous delivery would drop this line.
    b.line("let ctx := { ctx with timestamp := w.block.timestamp }".into());
    let commits = shell.transforms.iter().any(Option::is_some)
        || route.phases.iter().any(|p| writes_world(&p.actions));
    if commits {
        b.line("let mut w := w".into());
    }
    for id in b.predeclared.clone() {
        let ty = env.ty(&route.bindings[id.0 as usize].ty)?;
        b.line(format!("let mut {} : {ty} := default", env.name(id)));
    }
    if let Some(guard) = &shell.init_guard {
        for l in guard.lines().filter(|l| !l.trim().is_empty()) {
            b.fails = true;
            b.line(l.trim().to_string());
        }
    }
    let mut terminated = false;
    for (i, phase) in route.phases.iter().enumerate() {
        if (i == 0 && guards_read_entry(&route.guards, &shell.identity))
            || guards_read_entry(&phase.guards, &shell.identity)
            || shell.transforms[i].is_some()
            || reads_state(phase, StateVersion::Entry)
        {
            b.line(format!("let {ENTRY} := w.storage.{} inst", shell.field));
        }
        if i == 0 {
            b.guards(&route.guards, shell.init_guard.is_some())?;
        }
        b.guards(&phase.guards, false)?;
        if let Some((term, monadic)) = &shell.transforms[i] {
            b.line(format!("let {COMMITTED} := {ENTRY}"));
            if *monadic {
                b.fails = true;
                b.line(format!("let {COMMITTED} ← {term}"));
            } else {
                b.line(format!("let {COMMITTED} := {term}"));
            }
            b.line(format!("w := Cambrian.Generated.World.with{} w inst {COMMITTED}", shell.entity));
        } else if reads_state(phase, StateVersion::Committed) {
            b.line(format!("let {COMMITTED} := {ENTRY}"));
        }
        terminated = b.actions(&phase.actions)?;
        if terminated && i + 1 < route.phases.len() {
            return Err("phase after a terminating phase");
        }
    }
    if !terminated {
        if shell.has_result {
            return Err("result route path without a return");
        }
        b.line("pure w".into());
    }
    if b.fails && !shell.fail {
        return Err("a failure the fail-mode fact does not count");
    }
    let head = if shell.fail { "do" } else { "Id.run do" };
    Ok(format!("{head}\n{}", b.lines.join("\n")))
}

impl Body<'_, '_> {
    fn line(&mut self, s: String) {
        self.lines.push(format!("{}{s}", "  ".repeat(self.depth)));
    }

    fn term(&mut self, e: &crate::ir::checked::TExpr) -> R<String> {
        let mut p = Printer::new(self.env);
        let t = p.expr(e)?;
        self.fails |= p.lifted;
        Ok(t)
    }

    /// The `ThrowCode` a guard or `throw` raises.
    fn throw_term(&mut self, t: &ThrowTarget) -> R<String> {
        match t {
            ThrowTarget::Code(n) => Ok(format!("(Cambrian.ThrowCode.ofNat {n})")),
            ThrowTarget::Custom { name, args } => {
                let mut terms = Vec::new();
                for a in args {
                    let t = self.term(a)?;
                    terms.push(match self.env.int(&a.ty) {
                        Ok(_) => t,
                        Err(_) => format!("({t} : {})", self.env.ty(&a.ty)?),
                    });
                }
                Ok(crate::codegen::lean::core::error::custom_error_from_terms(
                    name,
                    terms,
                    self.shell.ast_entity,
                    self.shell.program,
                    self.env.nat,
                ))
            }
        }
    }

    fn guards(&mut self, guards: &[Guard], skip_from: bool) -> R<()> {
        let mut senders: Vec<String> = Vec::new();
        let mut code = None;
        for g in guards {
            match g {
                Guard::From { sender, throw } => {
                    if skip_from {
                        continue;
                    }
                    senders.push(match sender {
                        Sender::Member(m) => {
                            let s = if self.shell.identity.contains(m) { "inst" } else { ENTRY };
                            format!("ctx.sender == {s}.{m}")
                        }
                        Sender::Entity { entity, args } => {
                            let mut parts = vec![format!("{entity}.Identity.mk")];
                            for a in args {
                                parts.push(self.term(a)?);
                            }
                            format!("ctx.sender == {entity}.address ({})", parts.join(" "))
                        }
                    });
                    if code.is_none() {
                        code = throw.as_ref().map(|t| self.throw_term(t)).transpose()?;
                    }
                }
                Guard::Where { cond, throw } => {
                    self.flush_from(&mut senders, code.take());
                    let c = self.term(cond)?;
                    let code = self.throw_term(throw)?;
                    self.fails = true;
                    self.line(format!("if !{} then throw {code}", paren(&c)));
                }
            }
        }
        self.flush_from(&mut senders, code);
        Ok(())
    }

    fn flush_from(&mut self, senders: &mut Vec<String>, code: Option<String>) {
        if senders.is_empty() {
            return;
        }
        self.fails = true;
        let cond = senders.join(" || ");
        senders.clear();
        let code = code.unwrap_or_else(|| "(Cambrian.ThrowCode.ofNat 1)".into());
        self.line(format!("if !{} then throw {code}", paren(&cond)));
    }

    /// Prints `actions`; true when every path through them ends the route.
    fn actions(&mut self, actions: &[Action]) -> R<bool> {
        for a in actions {
            if self.action(a)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn branch(&mut self, actions: &[Action]) -> R<bool> {
        self.depth += 1;
        let done = self.actions(actions)?;
        // A `do` block cannot end in a `let` or a comment.
        if matches!(
            actions.last(),
            None | Some(Action::Let(..) | Action::LetSome(..) | Action::Note(_) | Action::PlatformEffect(_))
        ) {
            self.line("pure ()".into());
        }
        self.depth -= 1;
        Ok(done)
    }

    fn action(&mut self, a: &Action) -> R<bool> {
        match a {
            Action::Let(binder, e) => {
                let t = self.term(e)?;
                let p = self.env.binder(binder);
                self.line(format!("let {p} := {t}"));
                Ok(false)
            }
            Action::Note(text) => {
                self.line(format!("-- {}", text.replace('\n', " ")));
                Ok(false)
            }
            Action::PlatformEffect(call) => {
                self.line(format!("-- not supported on Lean: {}", call.replace('\n', " ")));
                Ok(false)
            }
            // Validation refuses these first (L21): the Lean model is one code version.
            Action::Upgrade { .. } => Err("EVM upgrade action"),
            Action::If(c, then_a, else_a) => {
                let c = self.term(c)?;
                self.line(format!("if {c} then"));
                let t = self.branch(then_a)?;
                if else_a.is_empty() {
                    return Ok(false);
                }
                self.line("else".into());
                let f = self.branch(else_a)?;
                Ok(t && f)
            }
            Action::Return(values) => {
                let v = match values.as_slice() {
                    [] if self.shell.has_result => return Err("bare return in a result route"),
                    [] => "w".to_string(),
                    [v] => format!("(w, {})", self.term(v)?),
                    vs => {
                        let parts = vs.iter().map(|v| self.term(v)).collect::<R<Vec<_>>>()?;
                        format!("(w, ({}))", parts.join(", "))
                    }
                };
                self.line(format!("return {v}"));
                Ok(true)
            }
            Action::Throw(t) => {
                let code = self.throw_term(t)?;
                self.fails = true;
                self.line(format!("throw {code}"));
                Ok(true)
            }
            Action::LetSome(binder, e) => {
                let t = self.term(e)?;
                let p = self.env.binder(binder);
                self.fails = true;
                self.line(format!("let some {p} := {t} | throw {}", error_string("let some on None")));
                Ok(false)
            }
            Action::LetNone(e) => {
                let t = self.term(e)?;
                self.fails = true;
                self.line(format!("if {}.isSome then throw {}", paren(&t), error_string("let none on Some")));
                Ok(false)
            }
            Action::For(binder, iter, body) => {
                let mut p = Printer::new(self.env);
                let (xs, _) = p.source_list(iter)?;
                self.fails |= p.lifted;
                let p = self.env.binder(binder);
                self.line(format!("for {p} in {xs} do"));
                self.branch(body)?;
                Ok(false)
            }
            Action::Emit { event, args } => {
                let ctor = crate::codegen::lean::evm::world::resolve_event_ctor(
                    self.shell.program,
                    self.shell.ast_entity,
                    event,
                )
                .ok_or("undeclared event")?;
                let mut payload = format!("Cambrian.Generated.Event.{ctor}");
                for a in args {
                    payload = format!("{payload} {}", paren(&self.term(a)?));
                }
                if !args.is_empty() {
                    payload = format!("({payload})");
                }
                self.line(format!("w := Cambrian.WorldState.emit w {payload}"));
                Ok(false)
            }
            Action::Send { message: Some((message, target)), args, dest, value, on_revert: Some(on), .. } => {
                self.remapped(on, false, |b, _| b.message(None, message, target, args, dest, value.as_ref()))?;
                Ok(false)
            }
            Action::Send { message: Some((message, target)), args, dest, value, .. } => {
                self.message(None, message, target, args, dest, value.as_ref())?;
                Ok(false)
            }
            Action::Send { message: None, dest, value, data, .. } => {
                match data {
                    Some(data) => {
                        if self.term(data)?.contains('←') {
                            return Err("value transfer with fallible data");
                        }
                        self.line("-- calldata is not modelled on Lean".into());
                        self.ledger_transfer(dest, value.as_ref(), true)?;
                    }
                    None => self.transfer(dest, value.as_ref())?,
                }
                Ok(false)
            }
            Action::Capture { binding, message, target, args, dest, value, on_revert: Some(on) } => {
                let name = self.env.name(*binding);
                let reply = self
                    .remapped(on, true, |b, r| b.message(r, message, target, args, dest, value.as_ref()))?
                    .expect("a capture has a reply");
                if self.predeclared.contains(binding) {
                    self.line(format!("{name} := {reply}"));
                } else {
                    self.line(format!("let {name} := {reply}"));
                }
                Ok(false)
            }
            Action::Capture { binding, message, target, args, dest, value, on_revert: None } => {
                let name = self.env.name(*binding);
                if self.predeclared.contains(binding) {
                    let tmp = self.fresh("v");
                    self.message(Some(tmp.clone()), message, target, args, dest, value.as_ref())?;
                    self.line(format!("{name} := {tmp}"));
                } else {
                    self.message(Some(name), message, target, args, dest, value.as_ref())?;
                }
                Ok(false)
            }
            Action::Deploy { entity, args, value } => {
                self.deploy(entity, args, value.as_ref())?;
                Ok(false)
            }
            Action::CallRoute { name, args } => {
                let target = self
                    .shell
                    .ast_entity
                    .routes
                    .iter()
                    .find(|r| r.name == *name)
                    .ok_or("unknown route")?;
                let callee_fails =
                    crate::codegen::lean::route::route_fail_mode(self.shell.program, self.shell.ast_entity, target);
                let host = crate::codegen::lean::evm::host::host_arg(self.shell.program, self.shell.entity, name);
                let mut call = format!("{}.Routes.{name} {host}w inst ctx", self.shell.entity);
                for a in args {
                    call = format!("{call} {}", paren(&self.term(a)?));
                }
                let call = match (target.return_type.is_some(), callee_fails) {
                    (false, false) => call,
                    (false, true) => format!("(← {call})"),
                    (true, false) => format!("({call}).1"),
                    (true, true) => format!("(← {call}).1"),
                };
                self.fails |= callee_fails;
                self.line(format!("w := {call}"));
                Ok(false)
            }
        }
    }
}

impl Body<'_, '_> {
    /// Appends a call to the ghost call log, at this route's message depth,
    /// before the call runs (P9).
    fn log_call(&mut self, target: &str, value: &str, kind: &str) {
        self.line(format!(
            "w := Cambrian.WorldState.logCall w {{ depth := ctx.depth, source := {}.address inst, target := {target}, value := {value}, kind := {kind} }}",
            self.shell.entity
        ));
    }

    fn fresh(&mut self, stem: &str) -> String {
        self.fresh += 1;
        format!("_cam_{stem}{}", self.fresh)
    }

    /// Argument terms in order; a fallible one is bound first, so it fails
    /// before the send value is evaluated (C1).
    fn call_args(&mut self, args: &[TExpr]) -> R<Vec<String>> {
        let mut out = Vec::new();
        for a in args {
            let t = self.term(a)?;
            if t.contains('←') {
                let x = self.fresh("arg");
                self.line(format!("let {x} := {t}"));
                out.push(x);
            } else {
                out.push(paren(&t));
            }
        }
        Ok(out)
    }

    /// A send value as `Cambrian.U256`.
    fn value_term(&mut self, value: &TExpr) -> R<String> {
        let t = self.term(value)?;
        Ok(if self.env.nat { format!("(BitVec.ofNat 256 {})", paren(&t)) } else { t })
    }

    fn identity_record(&mut self, entity: &str, args: &[TExpr]) -> R<String> {
        let mut parts = vec![format!("{entity}.Identity.mk")];
        for a in args {
            parts.push(paren(&self.term(a)?));
        }
        Ok(parts.join(" "))
    }

    /// `msg(args) ~> dest`, or `var x = msg(args) ~> dest` when `bind` names
    /// the result. The caller already committed (C29); nothing is read back.
    fn message(
        &mut self,
        bind: Option<String>,
        message: &str,
        target: &MessageTarget,
        args: &[TExpr],
        dest: &TExpr,
        value: Option<&TExpr>,
    ) -> R<()> {
        let program = self.shell.program;
        match target {
            MessageTarget::Entity(name) => {
                let TExprKind::EntityAddress { entity, args: id_args } = &dest.kind else {
                    return self.dispatch(bind, name, message, args, dest, value);
                };
                if entity != name {
                    return Err("send destination entity mismatch");
                }
                let callee = program.entities.iter().find(|e| e.name == *name).ok_or("unknown entity")?;
                let route = callee.routes.iter().find(|r| r.name == message).ok_or("unknown route")?;
                let id = self.identity_record(name, id_args)?;
                self.line(format!("let id' : {name}.Identity := {id}"));
                let args = self.call_args(args)?;
                let kind = call_kind(&call_ctor_name(name, message), &args);
                self.call_entity_route(bind, callee, route, &args, value, &kind)
            }
            MessageTarget::Extern(name) => {
                let decl = program.extern_entities.iter().find(|e| e.name == *name).ok_or("unknown extern")?;
                let route = decl.routes.iter().find(|r| r.name == message).ok_or("unknown extern route")?;
                let returns = route.return_type.is_some();
                if crate::codegen::lean::use_predictable_profile() {
                    let opaque = format!("Cambrian.Generated.Extern.{name}.Routes.{message}");
                    return self.opaque_call(bind, &opaque, &call_ctor_name(name, message), args, dest, value, returns, false);
                }
                self.host_call(bind, &call_ctor_name(name, message), args, dest, value, returns)
            }
            MessageTarget::Untyped => Err("untyped message"),
        }
    }

    /// A typed message with `on revert throw …` (plan `typed-call-failure-remap`):
    /// `emit` prints the call as usual, into a nested `do` block whose error,
    /// whatever it is (the callee's revert, a failed funding transfer, a
    /// host's refusal), becomes `on`. `on` is printed before the call, so its
    /// arguments read the caller's state as of the call. With `reply`, `emit`
    /// binds the reply to the name it is given; the result is the outer name.
    fn remapped(
        &mut self,
        on: &ThrowTarget,
        reply: bool,
        emit: impl FnOnce(&mut Self, Option<String>) -> R<()>,
    ) -> R<Option<String>> {
        if crate::codegen::lean::use_predictable_profile() {
            return Err("`on revert` in the predictable profile");
        }
        let code = self.throw_term(on)?;
        let inner = reply.then(|| self.fresh("r"));
        let saved = std::mem::take(&mut self.lines);
        self.depth += 2;
        self.line("let mut w := w".into());
        let emitted = emit(self, inner.clone());
        match &inner {
            Some(r) => self.line(format!(
                "pure (w, {r})) : Except Cambrian.ThrowCode (Cambrian.Generated.World × _)).mapError (fun _ => {code})"
            )),
            None => self.line(format!(
                "pure w) : Except Cambrian.ThrowCode Cambrian.Generated.World).mapError (fun _ => {code})"
            )),
        }
        self.depth -= 2;
        let body = std::mem::replace(&mut self.lines, saved);
        emitted?;
        self.fails = true;
        let w = self.fresh("w");
        let outer = reply.then(|| self.fresh("v"));
        match &outer {
            Some(x) => self.line(format!("let ({w}, {x}) ← ((do")),
            None => self.line(format!("let {w} ← ((do")),
        }
        self.lines.extend(body);
        self.line(format!("w := {w}"));
        Ok(outer)
    }

    /// `msg(args) ~> dest` with `dest : Address<E>` not pinned to an identity:
    /// a call outside the program, through the host under the `E.route`
    /// summary (P9-3, owner ruling Q1(a)).
    fn dispatch(
        &mut self,
        bind: Option<String>,
        entity: &str,
        message: &str,
        args: &[TExpr],
        dest: &TExpr,
        value: Option<&TExpr>,
    ) -> R<()> {
        let program = self.shell.program;
        let callee = program.entities.iter().find(|e| e.name == entity).ok_or("unknown entity")?;
        let route = callee.routes.iter().find(|r| r.name == message).ok_or("unknown route")?;
        let returns = route.return_type.is_some();
        if crate::codegen::lean::use_predictable_profile() {
            if !crate::codegen::lean::evm::dispatch::has_typed_dispatch_wrapper(program, entity, message) {
                return Err("send to a dynamic address without a dispatch wrapper");
            }
            let opaque = format!("Cambrian.Generated.Dispatch.{entity}.{message}");
            return self.opaque_call(bind, &opaque, &call_ctor_name(entity, message), args, dest, value, returns, true);
        }
        self.resolved_dispatch(bind, callee, route, args, dest, value)
    }

    /// `msg(args) ~> dest` with `dest : Address<E>` not pinned statically,
    /// resolved against the World at run time (plan `lean-receiver-resolution`
    /// §2.3): the live `E` instance at `dest` runs `E`'s route; an address
    /// held by other program code goes to the host's `_inProgram` field
    /// (always `havoc_all`); any other address to the host under the user's
    /// summary. A send kept on the host to avoid a cycle has no route arm.
    /// Every arm yields `World × T` (`T = Unit` for a route without result).
    fn resolved_dispatch(
        &mut self,
        bind: Option<String>,
        callee: &Entity,
        route: &crate::ast::Route,
        args: &[TExpr],
        dest: &TExpr,
        value: Option<&TExpr>,
    ) -> R<()> {
        let program = self.shell.program;
        let me = self.shell.entity;
        let returns = route.return_type.is_some();
        let d = self.call_args(std::slice::from_ref(dest))?.remove(0);
        let args = self.call_args(args)?;
        let v = match value {
            Some(v) => paren(&self.value_term(v)?),
            None => "0#256".to_string(),
        };
        let field = call_ctor_name(&callee.name, &route.name);
        self.log_call(&d, &v, &call_kind(&field, &args));
        self.callee_ctx(&v);
        let pair = |call: String| if returns { call } else { format!("({call}).map (fun w' => (w', ()))") };
        let host = |name: &str| {
            let call = |world: &str| {
                std::iter::once(format!("host.{name} {world} ctx' {d}")).chain(args.iter().cloned()).collect::<Vec<_>>().join(" ")
            };
            if value.is_some() {
                format!(
                    "(match Cambrian.WorldState.transfer w ({me}.address inst) {d} {v} with | .ok w' => {} | .error e => .error (Cambrian.WorldState.transferThrowCode e))",
                    pair(call("w'"))
                )
            } else {
                pair(call("w"))
            }
        };
        let fallback = format!(
            "if Cambrian.Generated.World.claimed w {d} then {} else {}",
            host(&format!("{field}_inProgram")),
            host(&field)
        );
        // As on the static path, an unbound value send to a route that takes no
        // value reverts.
        let check_payable = bind.is_none();
        let binder = bind.unwrap_or_else(|| "_".to_string());
        let w = self.fresh("w");
        self.fails = true;
        if crate::codegen::lean::evm::resolution::resolves(program, me, &callee.name) {
            let run =
                self.resolved_run(callee, route, &args, value.map(|_| (d.as_str(), v.as_str())), returns, check_payable)?;
            self.line(format!("let ({w}, {binder}) ← (match Cambrian.Generated.World.resolve{} w {d} with", callee.name));
            self.line(format!("  | some id' => {run}"));
            self.line(format!("  | none => {fallback})"));
        } else {
            self.line(format!("let ({w}, {binder}) ← ({fallback})"));
        }
        self.line(format!("w := {w}"));
        Ok(())
    }

    /// The route arm of a resolved call: `callee`'s `route` at `id'` with the
    /// message `ctx'`, as `Except ThrowCode (World × T)`. With a value, the
    /// value moves first (`WorldState.call`), as on the static path, and when
    /// `check_payable` a route that takes no value rejects a non-zero one.
    fn resolved_run(
        &mut self,
        callee: &Entity,
        route: &crate::ast::Route,
        args: &[String],
        value: Option<(&str, &str)>,
        returns: bool,
        check_payable: bool,
    ) -> R<String> {
        let program = self.shell.program;
        let me = self.shell.entity;
        let fails = crate::codegen::lean::route::route_fail_mode(program, callee, route);
        let host = crate::codegen::lean::evm::host::host_arg(program, &callee.name, &route.name);
        let call_at = |world: &str| {
            std::iter::once(format!("{}.Routes.{} {host}{world} id' ctx'", callee.name, lean_decl_ident(&route.name)))
                .chain(args.iter().cloned())
                .collect::<Vec<_>>()
                .join(" ")
        };
        let lift = |call: String| match (fails, returns) {
            (true, true) => call,
            (true, false) => format!("({call}).map (fun w' => (w', ()))"),
            (false, true) => format!("(Except.ok ({call}) : Except Cambrian.ThrowCode _)"),
            (false, false) => format!("(Except.ok ({call}, ()) : Except Cambrian.ThrowCode _)"),
        };
        let Some((d, v)) = value else {
            return Ok(lift(call_at("w")));
        };
        let run = format!(
            "Cambrian.WorldState.call w {{ to := {d}, src := {me}.address inst, value := {v} }} (fun {CW} => {})",
            lift(call_at(CW))
        );
        if check_payable && !crate::codegen::lean::evm::send::route_accepts_native_value(route, callee) {
            return Ok(format!(
                "(if {v} = 0#256 then {run} else Except.error (Cambrian.ThrowCode.ofNat {}) : Except Cambrian.ThrowCode _)",
                crate::platform_throw::NON_PAYABLE_VALUE
            ));
        }
        Ok(run)
    }

    /// The predictable profile's opaque `Extern` / `Dispatch` call (frozen, R1).
    #[allow(clippy::too_many_arguments)]
    fn opaque_call(
        &mut self,
        bind: Option<String>,
        opaque: &str,
        ctor: &str,
        args: &[TExpr],
        dest: &TExpr,
        value: Option<&TExpr>,
        returns: bool,
        dispatch: bool,
    ) -> R<()> {
        let d = self.call_args(std::slice::from_ref(dest))?.remove(0);
        let args = self.call_args(args)?;
        let me = self.shell.entity;
        let v = match value {
            Some(v) => paren(&self.value_term(v)?),
            None => "0#256".to_string(),
        };
        self.log_call(&d, &v, &call_kind(ctor, &args));
        match value {
            Some(_) => {
                self.ledger_lines(&d, &v);
                self.line(format!("let ctx' := Cambrian.MsgCtx.withValue {{ ctx with sender := {me}.address inst, depth := ctx.depth + 1 }} {v}"));
            }
            None if dispatch => self.line(format!("let ctx' := {{ ctx with sender := {me}.address inst, depth := ctx.depth + 1 }}")),
            None => self.line("let ctx' := { ctx with depth := ctx.depth + 1 }".into()),
        }
        let head = if dispatch { format!("{opaque} w {d} {v} ctx'") } else { format!("{opaque} w ctx'") };
        let call = std::iter::once(head).chain(args).collect::<Vec<_>>().join(" ");
        self.fails = true;
        self.bind_result(bind, &call, returns, true);
        Ok(())
    }

    /// A message leaving the program (extern route, `Address<E>` dispatch):
    /// log entry, value transfer, then `host.<field>` with the callee's
    /// message, whose sender is this instance (P9-3).
    fn host_call(
        &mut self,
        bind: Option<String>,
        field: &str,
        args: &[TExpr],
        dest: &TExpr,
        value: Option<&TExpr>,
        returns: bool,
    ) -> R<()> {
        let d = self.call_args(std::slice::from_ref(dest))?.remove(0);
        let args = self.call_args(args)?;
        let v = match value {
            Some(v) => paren(&self.value_term(v)?),
            None => "0#256".to_string(),
        };
        self.log_call(&d, &v, &call_kind(field, &args));
        if value.is_some() {
            self.ledger_lines(&d, &v);
        }
        self.callee_ctx(&v);
        let call = std::iter::once(format!("host.{field} w ctx' {d}")).chain(args).collect::<Vec<_>>().join(" ");
        self.fails = true;
        self.bind_result(bind, &call, returns, true);
        Ok(())
    }

    /// `ctx'`: the message this instance sends, carrying `value`.
    fn callee_ctx(&mut self, value: &str) {
        let me = self.shell.entity;
        self.line(format!("let ctx' := {{ ctx with sender := {me}.address inst, value := {value}, depth := ctx.depth + 1 }}"));
    }

    /// The ledger transfer of `v` from this instance to `d`.
    fn ledger_lines(&mut self, d: &str, v: &str) {
        let me = self.shell.entity;
        self.fails = true;
        self.line(format!("w ← (match Cambrian.WorldState.transfer w ({me}.address inst) {d} {v} with"));
        self.line("  | .ok w' => pure w'".into());
        self.line("  | .error e => throw (Cambrian.WorldState.transferThrowCode e))".into());
    }

    /// `w := …` for a call returning `World` (or `World × T` when `returns`),
    /// binding the result to `bind` when given.
    fn bind_result(&mut self, bind: Option<String>, call: &str, returns: bool, fails: bool) {
        let arrow = if fails { "←" } else { ":=" };
        match (bind, returns) {
            (Some(x), true) => {
                let w = self.fresh("w");
                self.line(format!("let ({w}, {x}) {arrow} {call}"));
                self.line(format!("w := {w}"));
            }
            (_, true) if fails => self.line(format!("w := (← {call}).1")),
            (_, true) => self.line(format!("w := ({call}).1")),
            (_, false) if fails => self.line(format!("w := (← {call})")),
            (_, false) => self.line(format!("w := {call}")),
        }
    }

    /// Runs `route` of `callee` at `id'` as a message from this instance,
    /// carrying `value` when given.
    fn call_entity_route(
        &mut self,
        bind: Option<String>,
        callee: &Entity,
        route: &crate::ast::Route,
        args: &[String],
        value: Option<&TExpr>,
        kind: &str,
    ) -> R<()> {
        let program = self.shell.program;
        let me = self.shell.entity;
        let callee_fails = crate::codegen::lean::route::route_fail_mode(program, callee, route);
        let returns = route.return_type.is_some();
        let literal = value.and_then(|v| match &v.kind {
            TExprKind::Int { value, .. } => Some(value.is_zero()),
            _ => None,
        });
        let value = value.map(|v| self.value_term(v)).transpose()?;
        match &value {
            Some(v) => self.line(format!(
                "let ctx' := Cambrian.MsgCtx.withValue {{ ctx with sender := {me}.address inst, depth := ctx.depth + 1 }} {}",
                paren(v)
            )),
            // A message without a value carries `msg.value = 0`, as on EVM; the
            // caller's own value stays with the caller.
            None if !crate::codegen::lean::use_predictable_profile() => {
                self.line(format!("let ctx' := {{ ctx with sender := {me}.address inst, value := 0#256, depth := ctx.depth + 1 }}"))
            }
            None => self.line(format!("let ctx' := {{ ctx with sender := {me}.address inst, depth := ctx.depth + 1 }}")),
        }
        let v = value.as_deref().map_or_else(|| "0#256".to_string(), paren);
        self.log_call(&format!("{}.address id'", callee.name), &v, kind);
        let host = crate::codegen::lean::evm::host::host_arg(program, &callee.name, &route.name);
        let call_at = |world: &str| {
            std::iter::once(format!("{}.Routes.{} {host}{world} id' ctx'", callee.name, lean_decl_ident(&route.name)))
                .chain(args.iter().cloned())
                .collect::<Vec<_>>()
                .join(" ")
        };
        let Some(value) = value else {
            let call = call_at("w");
            self.fails |= callee_fails;
            self.bind_result(bind, &call, returns, callee_fails);
            return Ok(());
        };
        self.fails = true;
        if bind.is_none() && !crate::codegen::lean::evm::send::route_accepts_native_value(route, callee) {
            // Only a non-zero value is rejected (the frozen predictable
            // profile rejects every one).
            let reject = format!("throw (Cambrian.ThrowCode.ofNat {})", crate::platform_throw::NON_PAYABLE_VALUE);
            if literal == Some(false) || crate::codegen::lean::use_predictable_profile() {
                self.line(reject);
                return Ok(());
            }
            if literal.is_none() {
                self.line(format!("if !({} = 0#256) then {reject}", paren(&value)));
            }
        }
        self.line(format!(
            "let callParams : Cambrian.WorldState.CallParams := {{ to := {}.address id', src := {me}.address inst, value := {value} }}",
            callee.name
        ));
        let call = call_at(CW);
        let body = match (callee_fails, returns) {
            (true, true) => format!("fun {CW} => {call}"),
            (true, false) => format!("fun {CW} => ({call}).map (fun w' => (w', ()))"),
            (false, true) => format!("fun {CW} => (Except.ok ({call}) : Except Cambrian.ThrowCode _)"),
            (false, false) => format!("fun {CW} => (Except.ok ({call}, ()) : Except Cambrian.ThrowCode _)"),
        };
        let call = format!("Cambrian.WorldState.call w callParams ({body})");
        self.bind_result(bind, &call, true, true);
        Ok(())
    }

    /// `~> dest with { value: v }`: the payable entry route of an in-program
    /// entity at `dest`, else a ledger transfer.
    fn transfer(&mut self, dest: &TExpr, value: Option<&TExpr>) -> R<()> {
        let program = self.shell.program;
        if let (TExprKind::EntityAddress { entity, args }, Some(v)) = (&dest.kind, value) {
            let callee = program.entities.iter().find(|e| e.name == *entity).ok_or("unknown entity")?;
            if let Some(route) = crate::codegen::lean::evm::send::resolve_payable_entry_route(callee) {
                let id = self.identity_record(entity, args)?;
                self.line(format!("let id' : {entity}.Identity := {id}"));
                return self.call_entity_route(None, callee, route, &[], Some(v), "Cambrian.Generated.Call.raw");
            }
        }
        self.ledger_transfer(dest, value, false)
    }

    /// A value transfer without a receiving route in the program: the ledger
    /// move, then, when `dest` is not an in-program entity, the receiver's code
    /// through `host.raw` (P9-3).
    fn ledger_transfer(&mut self, dest: &TExpr, value: Option<&TExpr>, data: bool) -> R<()> {
        let d = paren(&self.term(dest)?);
        let v = match value {
            Some(v) => paren(&self.value_term(v)?),
            None => "0#256".into(),
        };
        self.log_call(&d, &v, "Cambrian.Generated.Call.raw");
        let dynamic = !matches!(dest.kind, TExprKind::EntityAddress { .. });
        if dynamic
            && !crate::codegen::lean::use_predictable_profile()
            && crate::codegen::lean::evm::resolution::active(self.shell.program)
        {
            return self.resolved_raw(&d, &v, value.is_some() && !data);
        }
        self.ledger_lines(&d, &v);
        if dynamic && !crate::codegen::lean::use_predictable_profile() {
            self.callee_ctx(&v);
            self.line(format!("w ← host.raw w ctx' {d}"));
        }
        Ok(())
    }

    /// A raw transfer to a dynamic address under receiver resolution (plan
    /// §2.6): a value transfer without calldata to the live instance of an
    /// entity with a payable entry route runs that route, as the static path
    /// does; a transfer to any other live program instance moves the value and
    /// goes to `host.rawInProgram` (always `havoc_all`); any other address to
    /// `host.raw` under the user's summary.
    fn resolved_raw(&mut self, d: &str, v: &str, runs: bool) -> R<()> {
        let program = self.shell.program;
        let me = self.shell.entity;
        self.callee_ctx(v);
        let ledger = |name: &str| {
            format!(
                "(match Cambrian.WorldState.transfer w ({me}.address inst) {d} {v} with | .ok w' => host.{name} w' ctx' {d} | .error e => .error (Cambrian.WorldState.transferThrowCode e))"
            )
        };
        let fallback = format!("if Cambrian.Generated.World.claimed w {d} then {} else {}", ledger("rawInProgram"), ledger("raw"));
        let mut arms = Vec::new();
        if runs {
            for callee in &program.entities {
                let Some(route) = crate::codegen::lean::evm::resolution::raw_entry_route(callee) else { continue };
                if !crate::codegen::lean::evm::resolution::resolves(program, me, &callee.name) {
                    continue;
                }
                let run = self.resolved_run(callee, route, &[], Some((d, v)), route.return_type.is_some(), true)?;
                arms.push((callee.name.clone(), run));
            }
        }
        self.fails = true;
        if arms.is_empty() {
            self.line(format!("w ← ({fallback})"));
            return Ok(());
        }
        self.line("w ← (".to_string());
        for (name, run) in &arms {
            self.line(format!("  match Cambrian.Generated.World.resolve{name} w {d} with"));
            self.line(format!("  | some id' => ({run}).map Prod.fst"));
            self.line("  | none =>".to_string());
        }
        self.line(format!("  {fallback})"));
        Ok(())
    }

    /// `deploy E(args)`: installs a fresh instance at its CREATE2 identity and
    /// runs its constructor, as a message from this instance.
    fn deploy(&mut self, name: &str, args: &[TExpr], value: Option<&TExpr>) -> R<()> {
        let program = self.shell.program;
        let target = program.entities.iter().find(|e| e.name == name).ok_or("unknown entity")?;
        let ids: Vec<&crate::ast::Member> = target.members.iter().filter(|m| m.is_identity).collect();
        let init = target.routes.iter().find(|r| crate::ast::is_init_route(r));
        let mut terms = Vec::new();
        for a in args {
            let x = self.fresh("deploy_arg");
            let (t, ty) = (self.term(a)?, self.env.ty(&a.ty)?);
            self.line(format!("let {x} : {ty} := {t}"));
            terms.push(x);
        }
        let id_fields =
            ids.iter().zip(&terms).map(|(m, x)| format!("{} := {x}", m.name)).collect::<Vec<_>>().join(", ");
        self.line(format!("let id' : {name}.Identity := {{ {id_fields} }}"));
        let value = value.map(|v| self.value_term(v)).transpose()?;
        let me = self.shell.entity;
        self.line(format!(
            "let deploy_ctx := {{ ctx with sender := {me}.address inst, value := {}, depth := ctx.depth + 1 }}",
            value.as_deref().unwrap_or("0#256")
        ));
        self.log_call(
            &format!("{name}.address id'"),
            &value.as_deref().map_or_else(|| "0#256".to_string(), paren),
            &call_kind(&deploy_ctor_name(name), &terms),
        );
        let state_fields = ids.iter().map(|m| format!("{} := id'.{}", m.name, m.name)).collect::<Vec<_>>();
        let initial = if state_fields.is_empty() {
            format!("{name}.State.default")
        } else {
            format!("{{ {name}.State.default with {} }}", state_fields.join(", "))
        };
        let mut body = Vec::new();
        if let Some(route) = init {
            let guard = crate::codegen::lean::evm::deployment_authority::guard(
                program, target, route, "id'", "deploy_ctx.sender", 0,
            );
            body.extend(guard.lines().filter(|l| !l.trim().is_empty()).map(|l| l.trim().to_string()));
        }
        let deployed = crate::codegen::lean::evm::world::entity_deployed_field_name(name);
        body.push(format!(
            "if {DW}.storage.{deployed} id' then throw (Cambrian.ThrowCode.ofNat {})",
            crate::platform_throw::CREATE2_OCCUPIED
        ));
        body.push(format!("let {DW} := Cambrian.Generated.World.with{name} {DW} id' {initial}"));
        if let Some(init) = init {
            let host = crate::codegen::lean::evm::host::host_arg(program, name, &init.name);
            let call = std::iter::once(format!("{name}.Routes.{} {host}{DW} id' deploy_ctx", lean_decl_ident(&init.name)))
                .chain(terms[ids.len()..].iter().cloned())
                .collect::<Vec<_>>()
                .join(" ");
            let fails = crate::codegen::lean::route::route_fail_mode(program, target, init);
            let call = match (fails, init.return_type.is_some()) {
                (true, true) => format!("(← {call}).1"),
                (true, false) => format!("(← {call})"),
                (false, true) => format!("({call}).1"),
                (false, false) => call,
            };
            body.push(format!("let {DW} := {call}"));
        }
        self.fails = true;
        match value {
            None => {
                self.line("w ← do".into());
                self.depth += 1;
                self.line(format!("let {DW} := w"));
                for l in body {
                    self.line(l);
                }
                self.line(format!("pure {DW}"));
                self.depth -= 1;
            }
            Some(_) => {
                self.line(format!(
                    "let callParams : Cambrian.WorldState.CallParams := {{ to := {name}.address id', src := {me}.address inst, value := deploy_ctx.value }}"
                ));
                self.line(format!("w := (← Cambrian.WorldState.call w callParams (fun {DW} => do"));
                self.depth += 2;
                for l in body {
                    self.line(l);
                }
                self.line(format!("pure ({DW}, ()))).1"));
                self.depth -= 2;
            }
        }
        Ok(())
    }
}

fn guards_read_entry(guards: &[Guard], identity: &[String]) -> bool {
    let entry = |e: &TExpr| e.any(&mut |n| matches!(&n.kind, TExprKind::State { version: StateVersion::Entry, .. }));
    let throw_reads = |t: &ThrowTarget| matches!(t, ThrowTarget::Custom { args, .. } if args.iter().any(entry));
    guards.iter().any(|g| match g {
        Guard::Where { cond, throw } => entry(cond) || throw_reads(throw),
        Guard::From { sender, throw } => {
            throw.as_ref().is_some_and(throw_reads)
                || match sender {
                    Sender::Member(m) => !identity.contains(m),
                    Sender::Entity { args, .. } => args.iter().any(entry),
                }
        }
    })
}

fn reads_state(phase: &CheckedPhase, version: StateVersion) -> bool {
    let mut exprs = Vec::new();
    action_exprs(&phase.actions, &mut exprs);
    exprs.iter().any(|e| e.any(&mut |n| matches!(&n.kind, TExprKind::State { version: v, .. } if *v == version)))
}

fn writes_world(actions: &[Action]) -> bool {
    actions.iter().any(|a| match a {
        Action::If(_, t, f) => writes_world(t) || writes_world(f),
        Action::For(_, _, body) => writes_world(body),
        Action::Emit { .. }
        | Action::Send { .. }
        | Action::Capture { .. }
        | Action::Deploy { .. }
        | Action::CallRoute { .. } => true,
        _ => false,
    })
}

/// A `Call` constructor applied to argument terms.
fn call_kind(ctor: &str, args: &[String]) -> String {
    if args.is_empty() {
        return format!("Cambrian.Generated.Call.{ctor}");
    }
    format!("(Cambrian.Generated.Call.{ctor} {})", args.join(" "))
}

/// `lo..hi` as a list, empty when `lo >= hi` (C31).
pub(super) fn range_list(env: &Env, ty: &crate::ir::ty::Ty, lo: &str, hi: &str) -> R<String> {
    let (bits, signed) = env.int(ty)?;
    if signed && env.nat {
        return Ok(format!("(Cambrian.rangeInt {} {})", paren(lo), paren(hi)));
    }
    if signed {
        return Ok(format!("((Cambrian.rangeInt ({lo}).toInt ({hi}).toInt).map (BitVec.ofInt {bits}))"));
    }
    Ok(if env.nat || env.usize_nat(ty) {
        format!("(List.range' {} ({} - {}))", paren(lo), paren(hi), paren(lo))
    } else {
        let (lo, hi) = (to_nat(lo), to_nat(hi));
        format!("((List.range' {lo} ({hi} - {lo})).map (BitVec.ofNat {bits}))")
    })
}

/// A BitVec term as a `Nat`; a literal `(n : BitVec b)` is `n`.
pub(super) fn to_nat(t: &str) -> String {
    let lit = t
        .strip_prefix('(')
        .and_then(|r| r.strip_suffix(')'))
        .and_then(|r| r.split_once(" : "))
        .filter(|(n, ty)| {
            n.bytes().all(|c| c.is_ascii_digit())
                && (*ty == "Cambrian.U256"
                    || ty.strip_prefix("BitVec ").is_some_and(|b| b.bytes().all(|c| c.is_ascii_digit())))
        });
    match lit {
        Some((n, _)) => n.to_string(),
        None => format!("{}.toNat", paren(t)),
    }
}

/// The world inside a nested deploy block and a `WorldState.call` body (a
/// `let mut` cannot be shadowed).
const DW: &str = "w_deploy";
const CW: &str = "w_call";

/// The EVM `Error(string)` revert `require(…, msg)` raises.
fn error_string(msg: &str) -> String {
    format!("(Cambrian.ThrowCode.custom \"Error\" [Cambrian.ErrorArg.text \"{msg}\"])")
}

/// `t` as an operand: parenthesized unless one pair already encloses it.
pub(super) fn paren(t: &str) -> String {
    if !t.is_empty() && !t.contains(char::is_whitespace) && !t.starts_with(['!', '-', '¬', '~']) {
        return t.to_string();
    }
    let mut depth = 0usize;
    let enclosed = t.starts_with('(')
        && t.char_indices().all(|(i, c)| {
            match c {
                '(' => depth += 1,
                ')' => depth -= 1,
                _ => {}
            }
            depth > 0 || i + c.len_utf8() == t.len()
        });
    if enclosed { t.to_string() } else { format!("({t})") }
}

/// `var`s captured inside an action `if` (they outlive the branch).
fn branch_captures(actions: &[Action], nested: bool, out: &mut Vec<crate::ir::checked::BindingId>) {
    for a in actions {
        match a {
            Action::Capture { binding, .. } if nested && !out.contains(binding) => out.push(*binding),
            Action::If(_, t, f) => {
                branch_captures(t, true, out);
                branch_captures(f, true, out);
            }
            _ => {}
        }
    }
}
