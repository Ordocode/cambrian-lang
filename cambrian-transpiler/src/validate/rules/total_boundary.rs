// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! L19 — the Lean total boundary. Lean specifications evaluate their inputs,
//! guards and expected values as plain terms; only route invocations carry a
//! failure. An expression there that fails on EVM (a division by a
//! non-constant, a narrowing cast, checked arithmetic under `overflow-panic`,
//! a `pure fn` doing either) would become an ordinary value in Lean, so it is
//! refused instead of emitted as a model that diverges silently.

use super::super::registry::ValidateCtx;
use super::super::Diagnostic;
use crate::ast::{ContextSpec, Expr, ExpectThrowRef, InstanceArg, PathSegment, Program, TestEffect, TestEffectElement, TestStep};

pub fn run_l19(ctx: &ValidateCtx<'_>, diags: &mut Vec<Diagnostic>) {
    if ctx.lean.predictable {
        return;
    }
    let specs = crate::ir::checked::check_specs(ctx.program, crate::target::Domain::Evm).specs;
    let failing_pures = crate::codegen::lean::checked::checked_failing_pures(ctx.program, ctx.lean.nat, ctx.lean.overflow_panic);
    let mut v = Visitor { ctx, program: ctx.program, diags, specs, failing_pures };
    v.program();
}

struct Visitor<'a, 'd> {
    ctx: &'a ValidateCtx<'a>,
    program: &'a Program,
    diags: &'d mut Vec<Diagnostic>,
    /// The checked specifications (P11b-6e-4): a specification position fails
    /// exactly when the Lean frame would print a nested action for it.
    specs: Vec<crate::ir::checked::CheckedSpec>,
    failing_pures: std::collections::HashSet<String>,
}

impl Visitor<'_, '_> {
    fn check(&mut self, expr: &Expr, owner: &str, position: &str) {
        self.check_as(expr, owner, position, false);
    }

    /// A predicate the statement requires to hold (an invariant `check`, an
    /// `expect` condition): a route query in it that can fail makes it false
    /// rather than an ordinary value, so only other failures are L19's.
    fn check_prop(&mut self, expr: &Expr, owner: &str, position: &str) {
        self.check_as(expr, owner, position, true);
    }

    fn check_as(&mut self, expr: &Expr, owner: &str, position: &str, prop: bool) {
        let checked = self.specs.iter().find_map(|s| Some((s, s.exprs.get(&expr.id)?)));
        let fails = match checked {
            Some((spec, e)) => {
                let trace = spec.owner.starts_with("invariant ") && spec.subject.is_some();
                let status = if prop {
                    crate::codegen::lean::checked::spec_prop_status
                } else {
                    crate::codegen::lean::checked::spec_term_status
                };
                status(
                    e,
                    self.program,
                    spec.subject.as_deref().unwrap_or(""),
                    &spec.bindings,
                    self.ctx.lean.nat,
                    self.ctx.lean.overflow_panic,
                    &self.failing_pures,
                    trace,
                ) == Err("a term that can fail")
            }
            // Member defaults are not specification positions.
            None => crate::codegen::lean::member_transform_body_checked(
                expr,
                &self.program.pure_fns,
                self.ctx.lean.overflow_panic,
                self.ctx.lean.nat,
            ),
        };
        if fails {
            self.report(owner, position);
        }
    }

    fn report(&mut self, owner: &str, position: &str) {
        self.diags.push(Diagnostic::error(
            "L19",
            format!(
                "{owner}: {position} can fail on EVM (division by a non-constant, a narrowing cast, checked arithmetic under `overflow-panic`, a `pure fn` that does one of these, or a query of a route that can fail), but Lean evaluates specification expressions without a failure path, so the failure would become an ordinary value; compute it in a route, or use constant operands"
            ),
        ));
    }

    /// Whether the checked default prints a nested action the source test does
    /// not see (a `std::math` result that may not fit).
    fn default_lifts(&self, typed: &crate::ir::checked::TypedProgram, entity: &str, member: &str) -> bool {
        typed.default(entity, member).is_some_and(|d| {
            crate::codegen::lean::checked::print_closed_term(
                self.program,
                entity,
                &d.bindings,
                &d.value,
                self.ctx.lean.nat,
                self.ctx.lean.overflow_panic,
                &self.failing_pures,
            ) == Err("a constant or default that can fail")
        })
    }

    fn pins(&mut self, pins: &[(String, Expr)], owner: &str, what: &str) {
        for (name, value) in pins {
            self.check(value, owner, &format!("{what} '{name}'"));
        }
    }

    fn context(&mut self, context: &ContextSpec, owner: &str) {
        for (ns, field, value) in context.pins() {
            self.check(value, owner, &format!("context pin '{ns}::{field}'"));
        }
    }

    fn steps(&mut self, steps: &[TestStep], owner: &str) {
        for step in steps {
            self.step(step, owner);
        }
    }

    fn step(&mut self, step: &TestStep, owner: &str) {
        let each = |v: &mut Self, exprs: &[&Expr], what: &str| {
            for e in exprs {
                v.check(e, owner, what);
            }
        };
        match step {
            TestStep::SetContext { fields, .. } => {
                for (name, value) in fields {
                    self.check(value, owner, &format!("context value '{name}'"));
                }
            }
            TestStep::SetRegistry { .. } => {}
            TestStep::Let { value, .. } => each(self, &[value], "a `let` value"),
            TestStep::Call { args, .. } => each(self, &args.iter().collect::<Vec<_>>(), "a call argument"),
            TestStep::ExpectState { fields, .. } => {
                for (path, value) in fields {
                    let name = match path.first() {
                        Some(PathSegment::Field(f)) => f.as_str(),
                        _ => "state",
                    };
                    for seg in path {
                        if let PathSegment::Index(key) = seg {
                            self.check(key, owner, &format!("a key in the expected state of '{name}'"));
                        }
                    }
                    self.check(value, owner, &format!("the expected value of '{name}'"));
                }
            }
            TestStep::ExpectThrow { target } => match target {
                ExpectThrowRef::Custom { args, .. } => {
                    each(self, &args.iter().collect::<Vec<_>>(), "an expected error argument")
                }
                ExpectThrowRef::Panic(code) => each(self, &[code], "an expected panic code"),
                ExpectThrowRef::Numeric(_) | ExpectThrowRef::Platform(_) => {}
            },
            TestStep::ExpectReturn { value, .. } | TestStep::ExpectReturnLens { value, .. } => {
                each(self, &[value], "an expected return value")
            }
            TestStep::ExpectReturnTuple { values, .. } => {
                each(self, &values.iter().collect::<Vec<_>>(), "an expected return value")
            }
            TestStep::ExpectPred { cond } => self.check_prop(cond, owner, "an `expect` condition"),
            TestStep::ExpectEffects { elements, .. } => {
                for el in elements {
                    if let TestEffectElement::Effect(TestEffect::Send { args, dest, .. }) = el {
                        let mut exprs: Vec<&Expr> = args.iter().collect();
                        exprs.push(dest);
                        each(self, &exprs, "an expected effect argument");
                    }
                }
            }
            TestStep::ExpectEmit { args, .. } => each(self, &args.iter().collect::<Vec<_>>(), "an expected event argument"),
            TestStep::Assume { cond } => each(self, &[cond], "an `assume` condition"),
            TestStep::Bound { lo, hi, .. } => each(self, &[lo, hi], "a `bound` limit"),
            TestStep::SkipIf { cond } => each(self, &[cond], "a `skip if` condition"),
            TestStep::AdvanceTime { secs } => each(self, &[secs], "an `advanceTime` amount"),
            TestStep::DeployPeer { args, init_state, .. } => {
                each(self, &args.iter().collect::<Vec<_>>(), "a deploy argument");
                self.pins(init_state, owner, "deployed peer pin");
            }
        }
    }

    fn program(&mut self) {
        let p = self.program;
        let typed = crate::ir::checked::check_program(p, crate::target::Domain::Evm);
        for entity in &p.entities {
            for member in &entity.members {
                if let Some(default) = &member.default_value {
                    let owner = format!("entity '{}'", entity.name);
                    let position = format!("the default of member '{}'", member.name);
                    let reported = self.diags.len();
                    self.check(default, &owner, &position);
                    if self.diags.len() == reported && self.default_lifts(&typed, &entity.name, &member.name) {
                        self.report(&owner, &position);
                    }
                }
            }
        }
        for t in &p.tests {
            let owner = format!("test '{}'", t.name);
            self.pins(&t.init_state, &owner, "initial state pin");
            self.steps(&t.body, &owner);
        }
        for f in &p.fuzz_tests {
            let owner = format!("fuzz '{}'", f.name);
            self.pins(&f.init_state, &owner, "initial state pin");
            self.steps(&f.body, &owner);
        }
        for prop in &p.properties {
            let owner = format!("property '{}'", prop.name);
            self.pins(&prop.init_state, &owner, "initial state pin");
            self.context(&prop.context, &owner);
            self.steps(&prop.body, &owner);
            for inst in &prop.instances {
                self.pins(&inst.init_state, &owner, "instance state pin");
                for (name, arg) in &inst.bindings {
                    match arg {
                        InstanceArg::Concrete(e) => self.check(e, &owner, &format!("the value of '{name}'")),
                        InstanceArg::Range { lo, hi, .. } => {
                            self.check(lo, &owner, &format!("the range of '{name}'"));
                            self.check(hi, &owner, &format!("the range of '{name}'"));
                        }
                    }
                }
            }
        }
        for inv in &p.invariants {
            let owner = format!("invariant '{}'", inv.name);
            for args in &inv.constructions {
                for a in args {
                    self.check(a, &owner, "a `construct` argument");
                }
            }
            for inst in &inv.instances {
                self.pins(&inst.init, &owner, &format!("instance '{}' pin", inst.name));
            }
            self.context(&inv.context, &owner);
            for action in &inv.actions {
                self.steps(&action.body, &owner);
            }
            for check in &inv.checks {
                self.check_prop(check, &owner, "a `check`");
            }
            for track in &inv.track {
                self.check(&track.value, &owner, &format!("`track` binding '{}'", track.name));
            }
            for derived in &inv.derived {
                let owner = format!("{owner} derived '{}'", derived.name);
                self.steps(&derived.body, &owner);
                self.check(&derived.return_value, &owner, "the result");
            }
        }
    }
}
