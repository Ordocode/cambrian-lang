// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! `Ty` and `TExpr` → Lean terms for the default profile.
//!
//! Terms are printed inside a `do` block. A node that can fail prints as a
//! nested action `(← …)`, which Lean runs before the enclosing statement, in
//! the order the actions occur: the checked IR's evaluation order (C1). An
//! operand that runs only on one path (an `if` branch, the right operand of
//! `&&` / `||`, a `let` body) and contains such a node is printed as its own
//! `do` block, so its failure stays on that path.

use std::collections::HashSet;

use crate::ast::{BinOp, UnaryOp};
use crate::ir::cast::ExplicitCast;
use crate::analysis::builtin_registry::{BuiltinId, EvmFn, MathFn};
use crate::ir::checked::{
    Arm, ArmPattern, Binder, Binding, BindingId, Callee, Collect, Conversion, Fold, FormatPiece, Iter, Stage, StateVersion,
    TExpr, TExprKind,
};
use crate::ir::ty::{DeclarationScope, NominalKind, Scalar, Ty};
use crate::target::Domain;
use cambrian_core::U256;

use super::super::core::types::{
    lean_field_ident, lean_local_type_name, lean_safe_ident, lean_string_literal, program_type_ref,
    lean_enum_ctor, program_type_ref_predictable_checked,
};

pub(super) type R<T> = Result<T, &'static str>;

/// The phase-entry state, read by a plain member reference (C28).
pub(super) const ENTRY: &str = "s₀";
/// The committed state of the current phase, read by `^m`.
pub(super) const COMMITTED: &str = "s";

/// What the printer needs to know about the program and the route.
pub(super) struct Env<'a> {
    pub program: &'a crate::ast::Program,
    pub entity: &'a str,
    pub identity: &'a [String],
    pub bindings: &'a [Binding],
    pub nat: bool,
    pub overflow_panic: bool,
    /// Program `pure fn`s whose Lean definition returns `RouteResult`.
    pub failing_pures: &'a HashSet<String>,
    /// How a specification term names what it reads (P11b-6e-4); `None` in
    /// a route.
    pub spec: Option<&'a SpecFrame>,
    /// Set in a member transform's definition (P11b-6f).
    pub transform: Option<&'a TransformFrame>,
    /// The body of an init route that Solidity runs inline in the contract's
    /// constructor, before its runtime code is installed: its own address
    /// has no code there (land audit I).
    pub inline_init: bool,
}

/// How a member transform's definition reads state: `m` is the phase's entry
/// state `s`; `^m` of a member this phase also transforms is that member's
/// transform, applied to the same arguments (its term and whether it returns
/// `RouteResult`).
pub(crate) struct TransformFrame {
    pub committed: std::collections::HashMap<String, (String, bool)>,
}

/// How a Lean specification term names what it reads: the spec emitter's
/// names for bindings it renames (`result` as the call's `_result_N`, a peer
/// as its address), the subject's state term, the instances, and the world.
pub(crate) struct SpecFrame {
    pub names: std::collections::HashMap<String, String>,
    /// The subject's state at this position: `(Cambrian.Generated.World.c w inst)`,
    /// or the state parameter `s` of a `derived` helper.
    pub state: String,
    /// Peer / invariant instance → (entity, identity variable).
    pub instances: std::collections::HashMap<String, (String, String)>,
    /// Instances of a multi-instance invariant, read as `w.storage.<field> inst`
    /// (the form its `step` / `runTrace` machinery unfolds).
    pub storage_instances: std::collections::HashSet<String>,
    /// `None` where no `World` binder is in scope (an invariant's init seed):
    /// world reads have no term there.
    pub world: Option<String>,
    pub inst: String,
    /// The invariant's `TraceAcc` accumulator, where `trace::` reads are in scope.
    pub trace_acc: Option<String>,
    /// Set while [`print_spec_prop`] checks whether a predicate fails only
    /// through route queries: a query that can fail then prints as a value.
    pub queries_total: std::cell::Cell<bool>,
}

impl Env<'_> {
    pub fn name(&self, id: BindingId) -> String {
        let name = &self.bindings[id.0 as usize].name;
        match self.spec.and_then(|f| f.names.get(name)) {
            Some(n) => n.clone(),
            None => lean_safe_ident(name),
        }
    }

    pub fn binder(&self, b: &Binder) -> String {
        match b {
            Binder::Bind(id) => self.name(*id),
            Binder::Wildcard => "_".into(),
            Binder::Tuple(items) => {
                let parts: Vec<String> = items.iter().map(|b| self.binder(b)).collect();
                format!("({})", parts.join(", "))
            }
        }
    }

    /// `(bits, signed)` of an integer type on EVM. Under BitVec numerics every
    /// integer but `usize` has a fixed-width carrier; see [`Self::usize_nat`].
    pub fn int(&self, ty: &Ty) -> R<(u16, bool)> {
        ty.integer(Domain::Evm).ok_or("non-integer operand")
    }

    /// `usize` under BitVec numerics: a `Nat` carrying a 256-bit EVM value.
    pub fn usize_nat(&self, ty: &Ty) -> bool {
        !self.nat && matches!(ty, Ty::Scalar(Scalar::Usize))
    }

    pub fn ty(&self, ty: &Ty) -> R<String> {
        Ok(match ty {
            Ty::Scalar(s) => match s {
                Scalar::Bool => "Bool".into(),
                Scalar::UInt(_) | Scalar::Usize if self.nat => "Nat".into(),
                Scalar::Int(_) if self.nat => "Int".into(),
                Scalar::UInt(256) => "Cambrian.U256".into(),
                Scalar::UInt(b) | Scalar::Int(b) => format!("BitVec {b}"),
                Scalar::Usize => "Nat".into(),
                Scalar::Address => "Cambrian.Address".into(),
                Scalar::Pubkey => "Cambrian.Pubkey".into(),
                Scalar::String => "String".into(),
                Scalar::Bytes => "Cambrian.Bytes".into(),
                Scalar::BytesN(32) if self.nat => "Nat".into(),
                Scalar::BytesN(32) => "Cambrian.U256".into(),
                Scalar::BytesN(4) => "BitVec 32".into(),
                Scalar::BytesN(_) => return Err("fixed bytes other than bytes4 / bytes32"),
            },
            Ty::TypedAddress(_) => "Cambrian.Address".into(),
            Ty::Nominal(id) => match &id.scope {
                DeclarationScope::Entity(e) => format!("{e}.{}", lean_local_type_name(&id.name)),
                DeclarationScope::Program if crate::codegen::lean::use_predictable_profile() => {
                    program_type_ref_predictable_checked(&id.name)
                }
                DeclarationScope::Program => program_type_ref(&id.name, false),
                DeclarationScope::Library(_) => return Err("library type"),
            },
            Ty::Vec(t) => format!("(List {})", self.ty_arg(t)?),
            Ty::Map(k, v) => format!("(Cambrian.AddressMap {} {})", self.ty_arg(k)?, self.ty_arg(v)?),
            Ty::Option(t) => format!("(Option {})", self.ty_arg(t)?),
            Ty::Tuple(ts) => {
                let parts = ts.iter().map(|t| self.ty(t)).collect::<R<Vec<_>>>()?;
                format!("({})", parts.join(" × "))
            }
        })
    }
}

impl Env<'_> {
    /// `ty` as the argument of a type constructor.
    fn ty_arg(&self, ty: &Ty) -> R<String> {
        let t = self.ty(ty)?;
        Ok(if t.contains(' ') && !t.starts_with('(') { format!("({t})") } else { t })
    }
}

/// Prints one term; `lifted` records whether it contains a nested action.
/// What a fused `List.foldlM` step does with an element that passed every stage.
enum FusedTail<'t> {
    Fold { init: &'t TExpr, acc: &'t Binder, item: &'t Binder, body: &'t TExpr },
    Collect { out_ty: String, item: &'t Binder, body: &'t TExpr },
}

pub(super) struct Printer<'e, 'a> {
    pub env: &'e Env<'a>,
    pub lifted: bool,
}

impl<'e, 'a> Printer<'e, 'a> {
    pub fn new(env: &'e Env<'a>) -> Self {
        Self { env, lifted: false }
    }

    fn route_can_fail(&self, entity: &str, route: &str) -> bool {
        let program = self.env.program;
        let Some(ent) = program.entities.iter().find(|x| x.name == entity) else { return false };
        let Some(r) = ent.routes.iter().find(|r| r.name == route) else { return false };
        let settings = crate::analysis::LeanSettings { predictable: false, overflow_panic: self.env.overflow_panic, nat: self.env.nat };
        crate::analysis::lean_route_fail_mode(program, ent, r, settings)
    }

    pub(super) fn lift(&mut self, action: String) -> String {
        self.lifted = true;
        format!("(← {action})")
    }

    /// `e` as a term of a lazily evaluated position: a plain term when it
    /// cannot fail, else a `do` block that returns it.
    fn lazy(&mut self, e: &TExpr) -> R<(String, bool)> {
        let mut inner = Printer::new(self.env);
        let term = inner.expr(e)?;
        Ok(if !inner.lifted {
            (term, false)
        } else if e.ty == Ty::BOOL {
            (format!("(do pure ({term} : Bool))"), true)
        } else {
            (format!("(do pure {term})"), true)
        })
    }

    pub fn expr(&mut self, e: &TExpr) -> R<String> {
        let env = self.env;
        Ok(match &e.kind {
            TExprKind::Observed { instance, member } => {
                let f = env.spec.expect("Lean checked printer: a specification form in a route");
                let (entity, inst) = self.spec_instance(f, instance)?;
                let identity = env
                    .program
                    .entities
                    .iter()
                    .find(|x| x.name == entity)
                    .is_some_and(|x| x.members.iter().any(|m| m.is_identity && m.name == *member));
                let field = crate::codegen::lean::evm::world::entity_field_name(&entity);
                if identity {
                    format!("{inst}.{member}")
                } else if instance.is_none() {
                    format!("{}.{member}", f.state)
                } else {
                    let world = f.world.as_deref().ok_or("a peer read with no world in scope")?;
                    if instance.as_ref().is_some_and(|i| f.storage_instances.contains(i)) {
                        format!("({world}.storage.{field} {inst}).{member}")
                    } else {
                        format!("(Cambrian.Generated.World.{field} {world} {inst}).{member}")
                    }
                }
            }
            TExprKind::Call(Callee::Route { instance, route }, args) => {
                let f = env.spec.expect("Lean checked printer: a specification form in a route");
                let (entity, inst) = self.spec_instance(f, instance)?;
                let world = f.world.clone().ok_or("a route call with no world in scope")?;
                let mut parts = vec![format!("{entity}.Routes.{route}")];
                if !crate::codegen::lean::evm::host::spec_host_arg(env.program, &entity, route).is_empty() {
                    parts.push("host".into());
                }
                parts.extend([world, inst, "ctx".into()]);
                for a in args {
                    parts.push(self.expr(a)?);
                }
                // A query whose route can fail returns `RouteResult`: its value
                // is a nested action, so the failure stays observable.
                if !f.queries_total.get() && self.route_can_fail(&entity, route) {
                    format!("{}.snd", self.lift(parts.join(" ")))
                } else {
                    format!("({}).snd", parts.join(" "))
                }
            }
            TExprKind::Call(Callee::Query(q), args) => {
                let f = env.spec.expect("Lean checked printer: a specification form in a route");
                let mut parts = vec![lean_field_ident(q), f.state.clone()];
                for a in args {
                    parts.push(self.expr(a)?);
                }
                format!("({})", parts.join(" "))
            }
            TExprKind::Call(Callee::Trace(read), _) => {
                let f = env.spec.expect("Lean checked printer: a specification form in a route");
                let acc = f.trace_acc.as_deref().ok_or("a trace read outside an invariant check")?;
                match read {
                    crate::ir::checked::TraceRead::Length => format!("{acc}.len"),
                    crate::ir::checked::TraceRead::Count(r) => format!("{acc}.count_{r}"),
                    crate::ir::checked::TraceRead::LastWas(r) => format!("({acc}.last == LastAction.{r})"),
                }
            }
            TExprKind::Int { value, negative } => self.int_literal(&e.ty, value, *negative)?,
            TExprKind::Bool(b) => b.to_string(),
            TExprKind::Str(s) => lean_string_literal(s),
            TExprKind::Local(id) => env.name(*id),
            TExprKind::EntityConst { entity, name } => format!("{entity}.{name}"),
            TExprKind::State { member, version } if env.transform.is_some() && !env.identity.contains(member) => {
                let f = env.transform.unwrap();
                match (version, f.committed.get(member)) {
                    (StateVersion::Committed, Some((call, true))) => self.lift(call.clone()),
                    (StateVersion::Committed, Some((call, false))) => call.clone(),
                    _ => format!("{COMMITTED}.{member}"),
                }
            }
            TExprKind::State { member, version } => {
                if env.identity.iter().any(|m| m == member) {
                    format!("inst.{member}")
                } else {
                    let s = match version {
                        StateVersion::Entry => ENTRY,
                        StateVersion::Committed => COMMITTED,
                    };
                    format!("{s}.{member}")
                }
            }
            TExprKind::Msg(f) => self.msg(f)?,
            TExprKind::Sys(f) => self.sys(f)?,
            TExprKind::EntityAddress { entity, args } => {
                let mut parts = vec![format!("{entity}.Identity.mk")];
                for a in args {
                    parts.push(self.expr(a)?);
                }
                format!("({entity}.address ({}))", parts.join(" "))
            }
            TExprKind::Unary(op, x) => {
                let t = self.expr(x)?;
                match op {
                    UnaryOp::Not => format!("(!{t})"),
                    UnaryOp::Deref => t,
                    UnaryOp::Neg if env.nat => format!("(-{t})"),
                    UnaryOp::Neg if env.overflow_panic => self.lift(format!("Cambrian.checkedSSub 0 {t}")),
                    UnaryOp::Neg => format!("(-{t})"),
                }
            }
            TExprKind::Binary(op, a, b) => self.binary(op, a, b)?,
            TExprKind::Convert(c, x) => {
                let t = self.expr(x)?;
                self.convert(*c, t, &x.ty, &e.ty)?
            }
            TExprKind::Cast(c, x) => {
                let t = self.expr(x)?;
                self.cast(*c, t, &x.ty, &e.ty)?
            }
            TExprKind::If(c, t, f) => {
                let c = self.expr(c)?;
                let (t, tl) = self.lazy(t)?;
                let (f, fl) = self.lazy(f)?;
                if tl || fl {
                    let t = if tl { t } else { format!("(pure {t})") };
                    let f = if fl { f } else { format!("(pure {f})") };
                    self.lift(format!("if {c} then {t} else {f}"))
                } else {
                    format!("(if {c} then {t} else {f})")
                }
            }
            TExprKind::Let { binder, value, body } => {
                let v = self.expr(value)?;
                let p = env.binder(binder);
                let (b, lifted) = self.lazy(body)?;
                if lifted {
                    self.lift(format!("(do let {p} := {v}; {})", &b[4..b.len() - 1]))
                } else {
                    format!("(let {p} := {v}; {b})")
                }
            }
            TExprKind::Tuple(items) => {
                let parts = items.iter().map(|i| self.expr(i)).collect::<R<Vec<_>>>()?;
                format!("({})", parts.join(", "))
            }
            TExprKind::Array(items) => {
                let parts = items.iter().map(|i| self.expr(i)).collect::<R<Vec<_>>>()?;
                format!("([{}] : {})", parts.join(", "), env.ty(&e.ty)?)
            }
            TExprKind::TupleField(x, i) => {
                let Ty::Tuple(ts) = &x.ty else { return Err("tuple field of a non-tuple") };
                let t = self.expr(x)?;
                let mut path = ".2".repeat(*i);
                if *i + 1 < ts.len() {
                    path.push_str(".1");
                }
                format!("({t}){path}")
            }
            TExprKind::Field(x, f) => format!("({}).{}", self.expr(x)?, lean_field_ident(f)),
            TExprKind::Some(x) => format!("(Option.some {})", self.expr(x)?),
            TExprKind::None => format!("(Option.none : {})", env.ty(&e.ty)?),
            TExprKind::Record { id, fields } => {
                if id.kind != NominalKind::Record {
                    return Err("record literal of a non-record");
                }
                let parts = fields
                    .iter()
                    .map(|(f, v)| Ok(format!("{} := {}", lean_field_ident(f), self.expr(v)?)))
                    .collect::<R<Vec<_>>>()?;
                format!("({{ {} }} : {})", parts.join(", "), env.ty(&e.ty)?)
            }
            TExprKind::Call(Callee::Pure(f), args) => {
                if f.library.is_some() {
                    return Err("library pure fn call");
                }
                let mut parts = vec![format!("Cambrian.Generated.Pure.{}", f.name)];
                for a in args {
                    parts.push(self.expr(a)?);
                }
                let call = if parts.len() == 1 { parts.pop().unwrap() } else { format!("({})", parts.join(" ")) };
                if env.failing_pures.contains(&f.name) {
                    self.lift(call)
                } else {
                    call
                }
            }
            TExprKind::Call(Callee::Builtin(BuiltinId::Len), args) => {
                let x = self.expr(&args[0])?;
                let len = if args[0].ty == Ty::Scalar(Scalar::String) { "utf8ByteSize" } else { "length" };
                if env.nat || env.usize_nat(&e.ty) {
                    format!("({x}).{len}")
                } else {
                    let (bits, _) = env.int(&e.ty)?;
                    format!("(BitVec.ofNat {bits} ({x}).{len})")
                }
            }
            TExprKind::MapRead(m, k) => {
                let (m, k) = (self.expr(m)?, self.expr(k)?);
                format!("(Cambrian.AddressMap.lookup {m} {k} |>.get!)")
            }
            TExprKind::MapContains(m, k) => {
                let (m, k) = (self.expr(m)?, self.expr(k)?);
                format!("(Cambrian.AddressMap.keyExists {m} {k})")
            }
            TExprKind::VecIndex(xs, i) => {
                let bytes = xs.ty == Ty::Scalar(Scalar::Bytes);
                let xs = self.expr(xs)?;
                let nat_index = env.nat || env.usize_nat(&i.ty);
                let i = self.expr(i)?;
                let i = if nat_index { i } else { format!("({i}).toNat") };
                let byte = self.lift(format!("Cambrian.checkedListGet {xs} {i}"));
                // `Cambrian.Bytes` holds `BitVec 8`; a `u8` is a `Nat` under nat numerics.
                if bytes && env.nat {
                    format!("({byte}).toNat")
                } else {
                    byte
                }
            }
            TExprKind::Variant { id, variant, args } => {
                if id.kind != NominalKind::Enum {
                    return Err("variant of a non-enum");
                }
                let mut parts = vec![format!("{}.{}", env.ty(&e.ty)?, lean_enum_ctor(variant))];
                for a in args {
                    parts.push(self.expr(a)?);
                }
                if parts.len() == 1 { parts.pop().unwrap() } else { format!("({})", parts.join(" ")) }
            }
            TExprKind::Match(subject, arms) => self.match_expr(subject, arms)?,
            TExprKind::Bytes(bytes) => {
                let parts: Vec<String> = bytes.iter().map(|b| format!("{b}#8")).collect();
                format!("([{}] : Cambrian.Bytes)", parts.join(", "))
            }
            TExprKind::Const { .. } => return Err("library constant"),
            TExprKind::Call(Callee::Builtin(b), args) => self.builtin(*b, args, &e.ty)?,
            TExprKind::Fold(f) => self.fold(f)?,
            TExprKind::MapKeys(m) => self.member_map_keys(m)?.0,
            TExprKind::Collect(c) => self.collect(c)?,
        })
    }

    /// `List.foldl` over the iterated list after its stages, or
    /// `List.foldlM` when the body can fail. A stage lambda that can fail
    /// takes the fused form ([`Self::fold_fused`]).
    fn fold(&mut self, f: &Fold) -> R<String> {
        let env = self.env;
        let outer = std::mem::take(&mut self.lifted);
        let (mut xs, src_ty) = self.source_list(&f.iter)?;
        let fallible_stage = f.stages.iter().any(|s| match s {
            Stage::Filter(_, e) | Stage::Map(_, e) => self.total(e).is_err(),
            _ => false,
        });
        if fallible_stage {
            let tail = FusedTail::Fold { init: &f.init, acc: &f.acc, item: &f.item, body: &f.body };
            let r = self.fold_fused(&f.stages, xs, &src_ty, tail);
            self.lifted |= outer;
            return r;
        }
        xs = self.staged(xs, &f.stages)?;
        let xs_lifted = self.lifted;
        self.lifted = false;
        let init = self.expr(&f.init)?;
        let init_lifted = self.lifted;
        self.lifted |= xs_lifted | outer;
        let mut inner = Printer::new(env);
        let body = inner.expr(&f.body)?;
        let (fold, body) = if inner.lifted { ("List.foldlM", format!("do pure {body}")) } else { ("List.foldl", body) };
        let step = format!("(fun {} {} => {body})", env.binder(&f.acc), env.binder(&f.item));
        let call = if xs_lifted && init_lifted {
            format!("flip ({fold} {step}) {xs} {init}")
        } else {
            format!("{fold} {step} {init} {xs}")
        };
        Ok(if inner.lifted { self.lift(call) } else { format!("({call})") })
    }

    /// `for x in it { body }` / `it.<stages>.collect()`: the staged list
    /// mapped through the body. Stage lambdas must not fail.
    fn collect(&mut self, c: &Collect) -> R<String> {
        let env = self.env;
        let outer = std::mem::take(&mut self.lifted);
        let (xs, src_ty) = self.source_list(&c.iter)?;
        if c.stages.iter().any(|s| matches!(s, Stage::Filter(_, e) | Stage::Map(_, e) if self.total(e).is_err())) {
            let tail = FusedTail::Collect { out_ty: env.ty(&c.body.ty)?, item: &c.item, body: &c.body };
            let r = self.fold_fused(&c.stages, xs, &src_ty, tail);
            self.lifted |= outer;
            return r;
        }
        self.lifted |= outer;
        let xs = self.staged(xs, &c.stages)?;
        let mut inner = Printer::new(env);
        let body = inner.expr(&c.body)?;
        let item = env.binder(&c.item);
        Ok(if inner.lifted {
            self.lift(format!("List.mapM (fun {item} => do pure {body}) {xs}"))
        } else {
            format!("({xs}.map (fun {item} => {body}))")
        })
    }

    /// The list a fold or collect walks over, with its type.
    pub(super) fn source_list(&mut self, iter: &Iter) -> R<(String, String)> {
        let env = self.env;
        Ok(match iter {
            Iter::Vec(xs) => (self.expr(xs)?, env.ty(&xs.ty)?),
            Iter::Range(lo_e, hi) => {
                let (lo, hi) = (self.expr(lo_e)?, self.expr(hi)?);
                (super::route::range_list(env, &lo_e.ty, &lo, &hi)?, format!("List ({})", env.ty(&lo_e.ty)?))
            }
            Iter::Keys(m) => {
                let (keys, _, k, _) = self.member_map_keys(m)?;
                (keys, format!("List ({k})"))
            }
            Iter::Values(m) => {
                let (keys, map, _, v) = self.member_map_keys(m)?;
                (format!("({keys}.map (fun __k => (Cambrian.AddressMap.lookup {map} __k |>.get!)))"), format!("List ({v})"))
            }
            Iter::Entries(m) => {
                let (keys, map, k, v) = self.member_map_keys(m)?;
                (
                    format!("({keys}.map (fun __k => (__k, (Cambrian.AddressMap.lookup {map} __k |>.get!))))"),
                    format!("List ({k} × {v})"),
                )
            }
        })
    }

    /// `xs` after total stages. Applying `take` after a total lambda is
    /// unobservable; the list text stays left of each `take` count, the
    /// order in which `←` lifts run.
    fn staged(&mut self, mut xs: String, stages: &[Stage]) -> R<String> {
        let env = self.env;
        for stage in stages {
            xs = match stage {
                Stage::Filter(b, e) => format!("({xs}.filter (fun {} => {}))", env.binder(b), self.total(e)?),
                Stage::Map(b, e) => format!("({xs}.map (fun {} => {}))", env.binder(b), self.total(e)?),
                Stage::Take(n) => format!("({xs}.take {})", self.count(n)?),
                Stage::Enumerate => format!("({xs}.zipIdx.map Prod.swap)"),
            };
        }
        Ok(xs)
    }

    /// A map's key list with the map term and the key and value types: a
    /// storage member's own key list (insertion order, as on EVM), else the
    /// map's keys (`Cambrian.AddressMap.keys`, as the legacy printer did for
    /// a map parameter).
    fn member_map_keys(&mut self, m: &TExpr) -> R<(String, String, String, String)> {
        let env = self.env;
        match (&m.kind, &m.ty) {
            (TExprKind::State { member, version }, Ty::Map(k, v)) if !env.identity.contains(member) => {
                if let Some(f) = env.transform {
                    if *version == StateVersion::Committed && f.committed.contains_key(member) {
                        return Err("keys of a map committed in the same phase");
                    }
                    let s = COMMITTED;
                    return Ok((format!("{s}.{member}_keys"), format!("{s}.{member}"), env.ty(k)?, env.ty(v)?));
                }
                let s = match version {
                    StateVersion::Entry => ENTRY,
                    StateVersion::Committed => COMMITTED,
                };
                Ok((format!("{s}.{member}_keys"), format!("{s}.{member}"), env.ty(k)?, env.ty(v)?))
            }
            // An observed member keeps its key list when the entity or an
            // invariant iterates it: `<state>.<m>_keys` next to `<state>.<m>`.
            (TExprKind::Observed { instance, member }, Ty::Map(k, v)) => {
                let f = env.spec.ok_or("an observed read outside a specification")?;
                let (entity, _) = self.spec_instance(f, instance)?;
                let keeps = env
                    .program
                    .entities
                    .iter()
                    .find(|x| x.name == entity)
                    .is_some_and(|x| crate::codegen::lean::core::map_analysis::member_needs_keys_list(x, member));
                if !keeps {
                    return Err("keys of a member read outside its frame");
                }
                let (k, v) = (env.ty(k)?, env.ty(v)?);
                let t = self.expr(m)?;
                Ok((format!("{t}_keys"), t, k, v))
            }
            // A member keeps its own key list (insertion order); its keys are
            // never the map's.
            (TExprKind::State { .. } | TExprKind::Observed { .. }, _) => Err("keys of a member read outside its frame"),
            (_, Ty::Map(k, v)) => {
                let (k, v) = (env.ty(k)?, env.ty(v)?);
                let t = self.expr(m)?;
                Ok((format!("(Cambrian.AddressMap.keys {t})"), t, k, v))
            }
            _ => Err("keys of a value that is not a map"),
        }
    }

    /// A `take` count as a `Nat`.
    fn count(&mut self, n: &TExpr) -> R<String> {
        let t = self.expr(n)?;
        Ok(if self.env.nat || matches!(n.ty, Ty::Scalar(Scalar::Usize)) { t } else { format!("({t}).toNat") })
    }

    /// One `List.foldlM` over the source that runs every stage on an element
    /// before the next element, as EVM does, so a failing stage and a failing
    /// body report the failure of the first element that reaches one. Each
    /// `take` keeps a counter in the state; once one is reached, the remaining
    /// elements are skipped before any stage runs on them. The source, the
    /// counts and the initializer are arguments of an applied lambda, in
    /// source order, so their failures lift in that order.
    fn fold_fused(&mut self, stages: &[Stage], xs: String, src_ty: &str, tail: FusedTail) -> R<String> {
        let env = self.env;
        let mut counts = Vec::new();
        for s in stages {
            if let Stage::Take(n) = s {
                counts.push(self.count(n)?);
            }
        }
        let (init, init_ty) = match &tail {
            FusedTail::Fold { init, .. } => (self.expr(init)?, env.ty(&init.ty)?),
            FusedTail::Collect { out_ty, .. } => ("[]".to_string(), format!("List ({out_ty})")),
        };
        let k = counts.len();
        let enumerates = stages.iter().filter(|s| matches!(s, Stage::Enumerate)).count();
        // Counters in the state: one per `take`, then one index per `enumerate`.
        let cs: Vec<String> = (0..k)
            .map(|j| format!("_cam_c{j}"))
            .chain((0..enumerates).map(|q| format!("_cam_e{q}")))
            .collect();
        let state = std::iter::once("_cam_acc".to_string()).chain(cs.iter().cloned()).collect::<Vec<_>>();
        let tuple = |head: &str| {
            if cs.is_empty() {
                head.to_string()
            } else {
                format!("({head}, {})", cs.join(", "))
            }
        };
        let mut step =
            format!("do let {} := _cam_st; ", if cs.is_empty() { state[0].clone() } else { format!("({})", state.join(", ")) });
        if k > 0 {
            let reached: Vec<String> = (0..k).map(|j| format!("_cam_c{j} ≥ _cam_n{j}")).collect();
            step.push_str(&format!("if {} then pure _cam_st else do ", reached.join(" || ")));
        }
        let mut cur = "_cam_x".to_string();
        let (mut j, mut q) = (0, 0);
        for (i, s) in stages.iter().enumerate() {
            match s {
                Stage::Map(b, e) => {
                    let mut inner = Printer::new(env);
                    let v = inner.expr(e)?;
                    step.push_str(&format!("let {} := {cur}; let _cam_x{i} := {v}; ", env.binder(b)));
                    cur = format!("_cam_x{i}");
                }
                Stage::Filter(b, e) => {
                    let mut inner = Printer::new(env);
                    let c = inner.expr(e)?;
                    // A rejected element keeps the counters the stages before
                    // the filter advanced.
                    step.push_str(&format!(
                        "let {} := {cur}; if !({c} : Bool) then pure {} else do ",
                        env.binder(b),
                        tuple("_cam_acc")
                    ));
                }
                Stage::Take(_) => {
                    step.push_str(&format!("let _cam_c{j} := _cam_c{j} + 1; "));
                    j += 1;
                }
                Stage::Enumerate => {
                    step.push_str(&format!("let _cam_x{i} := (_cam_e{q}, {cur}); let _cam_e{q} := _cam_e{q} + 1; "));
                    cur = format!("_cam_x{i}");
                    q += 1;
                }
            }
        }
        let mut inner = Printer::new(env);
        match tail {
            FusedTail::Fold { acc, item, body, .. } => {
                let body = inner.expr(body)?;
                step.push_str(&format!(
                    "let {} := _cam_acc; let {} := {cur}; pure {}",
                    env.binder(acc),
                    env.binder(item),
                    tuple(&body)
                ));
            }
            FusedTail::Collect { item, body, .. } => {
                let body = inner.expr(body)?;
                step.push_str(&format!("let {} := {cur}; pure {}", env.binder(item), tuple(&format!("(_cam_acc ++ [{body}])"))));
            }
        }
        let params = std::iter::once(format!("(_cam_xs : {src_ty})"))
            .chain((0..k).map(|j| format!("(_cam_n{j} : Nat)")))
            .chain(std::iter::once(format!("(_cam_init : {init_ty})")))
            .collect::<Vec<_>>()
            .join(" ");
        let args = std::iter::once(xs).chain(counts).chain(std::iter::once(init)).collect::<Vec<_>>().join(" ");
        let zeros = if cs.is_empty() {
            "_cam_init".to_string()
        } else {
            format!("(_cam_init, {})", vec!["0"; cs.len()].join(", "))
        };
        let call = format!("(fun {params} => List.foldlM (fun _cam_st _cam_x => {step}) {zeros} _cam_xs) {args}");
        let r = self.lift(call);
        Ok(if cs.is_empty() { r } else { format!("{r}.1") })
    }

    fn total(&self, e: &TExpr) -> R<String> {
        let mut inner = Printer::new(self.env);
        let t = inner.expr(e)?;
        if inner.lifted {
            return Err("fallible lambda body");
        }
        Ok(t)
    }

    /// A builtin over the checker's argument types: `std::math` helpers take
    /// and return 256-bit words (`T` comes back through a conversion node).
    fn builtin(&mut self, b: BuiltinId, args: &[TExpr], ty: &Ty) -> R<String> {
        let env = self.env;
        let nat = env.nat;
        let mut terms = Vec::with_capacity(args.len());
        for a in args {
            terms.push(self.expr(a)?);
        }
        let signed = |a: &TExpr| env.int(&a.ty).is_ok_and(|(_, s)| s);
        let call = |name: &str| format!("(Cambrian.{name} {})", terms.join(" "));
        Ok(match b {
            BuiltinId::Math(f) => {
                if !matches!(f, MathFn::Abs | MathFn::Sign) && args.iter().any(signed) {
                    return Err("signed std::math operand");
                }
                // The checker converts a `usize` operand to the 256-bit word, so
                // no `Nat` reaches a helper under BitVec numerics.
                debug_assert!(!args.iter().any(|a| env.usize_nat(&a.ty)));
                let pick = |bv: &str, n: &str| call(if nat { n } else { bv });
                match f {
                    MathFn::Min | MathFn::Max => {
                        let op = if f == MathFn::Min { "<" } else { ">" };
                        format!(
                            "(let __x := {}; let __y := {}; if __x {op} __y then __x else __y)",
                            terms[0], terms[1]
                        )
                    }
                    MathFn::Clamp => pick("clamp", "clampNat"),
                    // A power outside the word: `0x11` (as on EVM) or a wrap.
                    MathFn::Pow if !nat && env.overflow_panic && !crate::analysis::literal_power_fits(args) => {
                        self.lift(format!("Cambrian.checkedPowO {}", terms.join(" ")))
                    }
                    MathFn::Pow => pick("pow", "powNat"),
                    MathFn::ModPow2 => pick("modpow2", "modpow2Nat"),
                    MathFn::MinMax => pick("minmax", "minmaxNat"),
                    MathFn::DivC | MathFn::DivR | MathFn::DivMod | MathFn::MulDiv => {
                        let (bv, n) = match f {
                            MathFn::DivC => ("Divc", "divcNat"),
                            MathFn::DivR => ("Divr", "divrNat"),
                            MathFn::DivMod => ("Divmod", "divmodNat"),
                            _ => ("Muldiv", "muldivNat"),
                        };
                        if env.nat {
                            call(n)
                        } else {
                            // Only `muldiv` can leave the word: `0x11` or a wrap.
                            let o = if f == MathFn::MulDiv && env.overflow_panic { "O" } else { "" };
                            self.lift(format!("Cambrian.checked{bv}{o} {}", terms.join(" ")))
                        }
                    }
                    MathFn::Abs if !nat && env.overflow_panic && crate::analysis::abs_may_overflow(args) => {
                        self.lift(format!("Cambrian.checkedAbsO {}", terms.join(" ")))
                    }
                    MathFn::Abs => call(match (nat, signed(&args[0])) {
                        (true, true) => "absInt",
                        (true, false) => "absNat",
                        (false, true) => "abs",
                        (false, false) => "absU",
                    }),
                    MathFn::Sign => match (nat, signed(&args[0])) {
                        (true, true) => call("signInt"),
                        (true, false) => format!("(Int.ofNat {})", call("signNat")),
                        (false, true) => call("sign"),
                        (false, false) => call("signU"),
                    },
                    // `(x * y) / z` and its remainder over the exact product. A
                    // zero divisor panics `0x12`; a quotient that does not fit
                    // panics `0x11` (as on EVM) or wraps, as `muldiv`.
                    MathFn::MulDivMod => {
                        let (x, y, z) = (&terms[0], &terms[1], &terms[2]);
                        if env.nat {
                            format!("(let __p := {x} * {y}; (__p / {z}, __p % {z}))")
                        } else {
                            let o = if env.overflow_panic { "O" } else { "" };
                            self.lift(format!("Cambrian.checkedMuldivmod{o} {x} {y} {z}"))
                        }
                    }
                }
            }
            BuiltinId::Format => {
                let TExprKind::Str(template) = &args[0].kind else { return Err("format template") };
                let pieces = crate::ir::checked::format_pieces(template).ok_or("format template")?;
                let mut values = args[1..].iter().zip(&terms[1..]);
                let mut parts = Vec::new();
                for piece in pieces {
                    parts.push(match piece {
                        FormatPiece::Text(t) => lean_string_literal(&t),
                        FormatPiece::Hole { width, zero } => {
                            let (a, v) = values.next().ok_or("format template")?;
                            if a.ty == Ty::STRING {
                                if width == 0 { v.clone() } else { format!("(Cambrian.formatStr {width} {v})") }
                            } else {
                                let int = match (nat, signed(a)) {
                                    (true, true) => v.clone(),
                                    (true, false) => format!("(Int.ofNat {v})"),
                                    (false, true) => format!("({v}).toInt"),
                                    (false, false) => format!("(Int.ofNat ({v}).toNat)"),
                                };
                                format!("(Cambrian.formatDec {width} {zero} {int})")
                            }
                        }
                    });
                }
                match parts.len() {
                    0 => "\"\"".to_owned(),
                    1 => parts.remove(0),
                    _ => format!("({})", parts.join(" ++ ")),
                }
            }
            BuiltinId::Parse { bits, signed: s } => {
                let radix = if nat { terms[1].clone() } else { super::route::to_nat(&terms[1]) };
                let f = if s { "parseRadixSignedNat?" } else { "parseRadixNat?" };
                let core = format!("(Cambrian.{f} {} {radix} {bits})", terms[0]);
                if nat {
                    core
                } else {
                    let Ty::Option(inner) = ty else { return Err("parse result") };
                    let (width, _) = env.int(inner)?;
                    let inject =
                        if s { format!("Cambrian.signedNatToBitVec {width}") } else { format!("BitVec.ofNat {width}") };
                    format!("({core}.map ({inject}))")
                }
            }
            BuiltinId::Hash | BuiltinId::Evm(EvmFn::Keccak256) => {
                let parts: R<Vec<(bool, String)>> =
                    args.iter().zip(&terms).map(|(a, t)| self.abi_part(&a.ty, t, 0)).collect();
                let bytes = match parts {
                    Ok(parts) => {
                        let parts: Vec<String> = parts.iter().map(part_ctor).collect();
                        format!("(Cambrian.abiEncodeTuple [{}])", parts.join(", "))
                    }
                    // No exact serializer for a type: the ordered source types and
                    // the values, as an explicit overapproximation (as legacy).
                    Err(_) => self.abstract_encoding(".structured", args, &terms)?,
                };
                let h = format!("(Cambrian.keccakBytes {bytes})");
                if nat { format!("({h}).toNat") } else { h }
            }
            BuiltinId::Len => unreachable!(),
            // `String.split(delim)` → `String.splitOn`, as the legacy printer.
            BuiltinId::Split if terms.len() == 2 => format!("(({}).splitOn {})", terms[0], terms[1]),
            BuiltinId::Split => return Err("split"),
            // `abi.encodePacked` bytes of each argument at its own width, as the
            // EVM printer passes them (P11b-6f; the legacy encoder's shape).
            BuiltinId::Evm(f @ (EvmFn::Keccak256Packed | EvmFn::Sha256)) => {
                let mut parts = Vec::with_capacity(args.len());
                for (a, t) in args.iter().zip(&terms) {
                    parts.push(self.packed_part(&a.ty, t)?);
                }
                let bytes = match parts.len() {
                    0 => return Err("a packed hash of nothing"),
                    1 => parts.remove(0),
                    _ => format!("({})", parts.join(" ++ ")),
                };
                // SHA-256 is the opaque host unless `lean.sha256: concrete`.
                let hash = match f {
                    EvmFn::Keccak256Packed => "Cambrian.keccakBytes",
                    _ if crate::codegen::lean::use_sha256_concrete() => "Cambrian.SHA256.digest",
                    _ => "Cambrian.sha256PackedHost",
                };
                let h = format!("({hash} {bytes})");
                if nat { format!("({h}).toNat") } else { h }
            }
            // `ecrecover (digest : U256) (v : BitVec 8) (r s : U256) : Address`.
            BuiltinId::Evm(EvmFn::Ecrecover) if nat => format!(
                "(Cambrian.ecrecover (BitVec.ofNat 256 ({})) (BitVec.ofNat 8 ({})) (BitVec.ofNat 256 ({})) (BitVec.ofNat 256 ({})))",
                terms[0], terms[1], terms[2], terms[3]
            ),
            BuiltinId::Evm(EvmFn::Ecrecover) => format!("(Cambrian.ecrecover {})", terms.join(" ")),
            // Four big-endian selector bytes, then the `abi.encode` of the
            // arguments (`abi.encodeWithSelector`).
            BuiltinId::Evm(EvmFn::EncodeCall) => {
                let sel = if nat { format!("({})", terms[0]) } else { format!("({}).toNat", terms[0]) };
                let mut parts = Vec::with_capacity(args.len() - 1);
                for (a, t) in args[1..].iter().zip(&terms[1..]) {
                    parts.push(part_ctor(&self.abi_part(&a.ty, t, 0)?));
                }
                format!("(Cambrian.abiPackedNat 4 {sel} ++ Cambrian.abiEncodeTuple [{}])", parts.join(", "))
            }
            // Land audit I: the World's code model (`World.codeSize`). An init
            // route Solidity runs inline sees no code at its own address.
            BuiltinId::Evm(EvmFn::CodeSize) => {
                if env.transform.is_some() {
                    return Err("a code-size read in a member transform");
                }
                let world = match env.spec {
                    Some(f) => f.world.clone().ok_or("a code-size read before the specification's world exists")?,
                    None => "w".to_string(),
                };
                let a = &terms[0];
                let read = format!("(Cambrian.Generated.World.codeSize {world} {a})");
                let read = if env.inline_init {
                    format!("(if {a} = {}.address inst then 0#256 else {read})", env.entity)
                } else {
                    read
                };
                if nat { format!("({read}).toNat") } else { read }
            }
            BuiltinId::Evm(_) => return Err("evm intrinsic"),
            BuiltinId::Sha256Bytes => return Err("sha256"),
        })
    }

    /// The `abi.encodePacked` bytes of a value of type `ty`.
    fn packed_part(&self, ty: &Ty, t: &str) -> R<String> {
        let nat = self.env.nat;
        let n = |t: &str| if nat { format!("({t})") } else { format!("({t}).toNat") };
        Ok(match ty {
            Ty::Scalar(Scalar::UInt(bits)) => format!("(Cambrian.abiPackedNat {} {})", bits / 8, n(t)),
            Ty::Scalar(Scalar::BytesN(32)) => format!("(Cambrian.abiPackedNat 32 {})", n(t)),
            Ty::Scalar(Scalar::Usize) => format!("(Cambrian.abiPackedNat 32 ({t}))"),
            Ty::Scalar(Scalar::Int(bits)) => {
                let i = if nat { format!("({t})") } else { format!("({t}).toInt") };
                format!("(Cambrian.abiPackedInt {} {i})", bits / 8)
            }
            Ty::Scalar(Scalar::Bool) => format!("(Cambrian.abiPackedNat 1 (if {t} then 1 else 0))"),
            Ty::Scalar(Scalar::Address) | Ty::TypedAddress(_) => format!("(Cambrian.abiPackedNat 20 ({t}).toNat)"),
            Ty::Scalar(Scalar::String) => format!("(Cambrian.abiPackedString {t})"),
            Ty::Scalar(Scalar::Bytes) => format!("({t})"),
            _ => return Err("packed hash of a value without an exact encoding here"),
        })
    }

    /// `Cambrian.abstractEncoding mode [types] (values)`: the encoding of values
    /// with no exact serializer here, with their source types.
    fn abstract_encoding(&self, mode: &str, args: &[TExpr], terms: &[String]) -> R<String> {
        let types = args.iter().map(|a| self.encoding_type(&a.ty, 0)).collect::<R<Vec<_>>>()?;
        let values = if terms.len() == 1 { format!("({})", terms[0]) } else { format!("({})", terms.join(", ")) };
        Ok(format!("(Cambrian.abstractEncoding {mode} [{}] {values})", types.join(", ")))
    }

    /// The `EncodingSourceType` of `ty`.
    fn encoding_type(&self, ty: &Ty, depth: u32) -> R<String> {
        if depth > 8 {
            return Err("an encoding type nested too deep");
        }
        let scope = |s: &DeclarationScope| -> R<String> {
            Ok(match s {
                DeclarationScope::Program => ".program".to_string(),
                DeclarationScope::Entity(e) => format!("(.entity \"{e}\")"),
                DeclarationScope::Library(l) => format!("(.library \"{l}\")"),
            })
        };
        let list = |this: &Self, ts: &[&Ty]| -> R<String> {
            Ok(ts.iter().map(|t| this.encoding_type(t, depth + 1)).collect::<R<Vec<_>>>()?.join(", "))
        };
        Ok(match ty {
            Ty::Scalar(Scalar::BytesN(32)) => "(.fixedBytes 32)".into(),
            Ty::Scalar(Scalar::BytesN(n)) => format!("(.fixedBytes {n})"),
            Ty::Scalar(Scalar::UInt(b)) => format!("(.integer {b} false)"),
            Ty::Scalar(Scalar::Usize) => "(.integer 256 false)".into(),
            Ty::Scalar(Scalar::Int(b)) => format!("(.integer {b} true)"),
            Ty::Scalar(Scalar::Bool) => ".boolean".into(),
            Ty::Scalar(Scalar::Address) | Ty::TypedAddress(_) => ".address".into(),
            Ty::Scalar(Scalar::String) => ".string".into(),
            Ty::Scalar(Scalar::Bytes) => ".bytes".into(),
            Ty::Scalar(Scalar::Pubkey) => return Err("a pubkey has no encoding type"),
            Ty::Nominal(id) if id.kind == NominalKind::Record => format!("(.record {} \"{}\")", scope(&id.scope)?, id.name),
            Ty::Nominal(id) => format!("(.enumeration {} \"{}\")", scope(&id.scope)?, id.name),
            Ty::Vec(t) => format!("(.application \"Vec\" [{}])", list(self, &[t])?),
            Ty::Option(t) => format!("(.application \"Option\" [{}])", list(self, &[t])?),
            Ty::Map(k, v) => format!("(.application \"HashMap\" [{}])", list(self, &[k, v])?),
            Ty::Tuple(ts) => format!("(.tuple [{}])", list(self, &ts.iter().collect::<Vec<_>>())?),
        })
    }

    /// One `abi.encode` slot of a value of type `ty`: `(dynamic, bytes)`.
    fn abi_part(&self, ty: &Ty, t: &str, depth: u32) -> R<(bool, String)> {
        let nat = self.env.nat;
        let word = |n: String| (false, format!("(Cambrian.abiPackedNat 32 {n})"));
        Ok(match ty {
            Ty::Scalar(Scalar::UInt(_) | Scalar::Usize | Scalar::BytesN(32)) => {
                word(if nat || matches!(ty, Ty::Scalar(Scalar::Usize)) { format!("({t})") } else { format!("({t}).toNat") })
            }
            Ty::Scalar(Scalar::Int(_)) => {
                let i = if nat { format!("({t})") } else { format!("({t}).toInt") };
                (false, format!("(Cambrian.abiPackedInt 32 {i})"))
            }
            Ty::Scalar(Scalar::Bool) => word(format!("(if {t} then 1 else 0)")),
            Ty::Scalar(Scalar::Address) | Ty::TypedAddress(_) => word(format!("({t}).toNat")),
            Ty::Scalar(Scalar::String) => (true, format!("(Cambrian.abiEncodeBytes (Cambrian.abiPackedString {t}))")),
            Ty::Scalar(Scalar::Bytes) => (true, format!("(Cambrian.abiEncodeBytes {t})")),
            Ty::Vec(elem) if depth < 8 => {
                let x = format!("__abi_e{depth}");
                let part = self.abi_part(elem, &x, depth + 1)?;
                (
                    true,
                    format!(
                        "(Cambrian.abiPackedNat 32 ({t}).length ++ Cambrian.abiEncodeTuple (({t}).map fun {x} => {}))",
                        part_ctor(&part)
                    ),
                )
            }
            Ty::Nominal(id) if id.kind == NominalKind::Record && depth < 8 => {
                let types = crate::ir::scoped_types::ScopedTypes::new(self.env.program, id.scope.clone());
                let fields = types.record_fields(id).ok_or("record without resolved fields")?;
                let mut parts = Vec::with_capacity(fields.len());
                for (name, fty) in &fields {
                    parts.push(self.abi_part(fty, &format!("({t}).{}", lean_field_ident(name)), depth + 1)?);
                }
                let dynamic = parts.iter().any(|p| p.0);
                let parts: Vec<String> = parts.iter().map(part_ctor).collect();
                (dynamic, format!("(Cambrian.abiEncodeTuple [{}])", parts.join(", ")))
            }
            _ => return Err("hash of a value without an exact ABI encoding here"),
        })
    }

    /// How many leading arms are reachable: Lean rejects an alternative after
    /// the earlier ones already cover every value (`| _ =>` after `some` /
    /// `none`, every enum variant, or both booleans).
    fn reachable_arms(&self, subject: &TExpr, arms: &[Arm]) -> usize {
        let variants = match &subject.ty {
            Ty::Nominal(id) if id.kind == NominalKind::Enum => {
                let program = self.env.program;
                let decl = match &id.scope {
                    DeclarationScope::Entity(e) => program
                        .entities
                        .iter()
                        .find(|x| x.name == *e)
                        .and_then(|x| x.enums.iter().find(|en| en.name == id.name)),
                    _ => program.enums.iter().find(|en| en.name == id.name),
                };
                decl.map(|d| d.variants.len())
            }
            _ => None,
        };
        let mut seen: HashSet<String> = HashSet::new();
        for (i, arm) in arms.iter().enumerate() {
            let covered = match &arm.pattern {
                ArmPattern::Wildcard | ArmPattern::Bind(_) => return i + 1,
                ArmPattern::Some(b) if matches!(b, Binder::Bind(_) | Binder::Wildcard) => {
                    seen.insert("some".into());
                    seen.contains("none")
                }
                ArmPattern::None => {
                    seen.insert("none".into());
                    seen.contains("some")
                }
                ArmPattern::Bool(b) => {
                    seen.insert(b.to_string());
                    seen.len() == 2
                }
                ArmPattern::Variant { name, fields } if fields.iter().all(|f| matches!(f, Binder::Bind(_) | Binder::Wildcard)) => {
                    seen.insert(name.clone());
                    variants.is_some_and(|n| seen.len() == n)
                }
                _ => false,
            };
            if covered {
                return i + 1;
            }
        }
        arms.len()
    }

    fn match_expr(&mut self, subject: &TExpr, arms: &[Arm]) -> R<String> {
        let env = self.env;
        let arms = &arms[..self.reachable_arms(subject, arms)];
        let subj = self.expr(subject)?;
        let mut bodies = Vec::with_capacity(arms.len());
        let mut any_lifted = false;
        for arm in arms {
            let (b, lifted) = self.lazy(&arm.body)?;
            any_lifted |= lifted;
            bodies.push((b, lifted));
        }
        let bodies: Vec<String> = bodies
            .into_iter()
            .map(|(b, lifted)| if any_lifted && !lifted { format!("(pure {b})") } else { b })
            .collect();
        let int_arms = arms.iter().any(|a| matches!(a.pattern, ArmPattern::Int(_)));
        let term = if int_arms {
            let x = "__subject";
            let mut chain = String::new();
            let mut tail = None;
            for (arm, body) in arms.iter().zip(&bodies) {
                match &arm.pattern {
                    ArmPattern::Int(v) => {
                        let lit = self.int_literal(&subject.ty, v, false)?;
                        chain.push_str(&format!("if {x} == {lit} then {body} else "));
                    }
                    ArmPattern::Wildcard => tail = Some(body.clone()),
                    ArmPattern::Bind(id) => tail = Some(format!("(let {} := {x}; {body})", env.name(*id))),
                    _ => return Err("integer match with a non-integer arm"),
                }
            }
            let Some(tail) = tail else { return Err("integer match without a catch-all") };
            format!("let {x} := {subj}; {chain}{tail}")
        } else {
            let mut out = format!("match {subj} with");
            for (arm, body) in arms.iter().zip(&bodies) {
                let pat = match &arm.pattern {
                    ArmPattern::Variant { name, fields } => {
                        let mut p = vec![format!("{}.{}", env.ty(&subject.ty)?, lean_enum_ctor(name))];
                        p.extend(fields.iter().map(|b| env.binder(b)));
                        p.join(" ")
                    }
                    ArmPattern::Bool(b) => b.to_string(),
                    ArmPattern::Some(b) => format!("some {}", env.binder(b)),
                    ArmPattern::None => "none".into(),
                    ArmPattern::Bind(id) => env.name(*id),
                    ArmPattern::Wildcard => "_".into(),
                    ArmPattern::Int(_) => unreachable!(),
                };
                out.push_str(&format!(" | {pat} => {body}"));
            }
            out
        };
        Ok(if any_lifted { self.lift(format!("({term})")) } else { format!("({term})") })
    }

    fn int_literal(&self, ty: &Ty, value: &U256, negative: bool) -> R<String> {
        let digits = if value.fits_u128() {
            value.to_display_decimal()
        } else {
            format!("0x{}", crate::ast::u256_hex_digits(value))
        };
        let env = self.env;
        if let Ok((bits, signed)) = env.int(ty) {
            return Ok(match (env.nat, signed, negative) {
                (true, true, true) => format!("(-{digits} : Int)"),
                (true, true, false) => format!("({digits} : Int)"),
                (true, false, _) => digits,
                (false, _, true) => format!("(BitVec.ofInt {bits} (-{digits}))"),
                (false, _, false) => format!("({digits} : {})", env.ty(ty)?),
            });
        }
        if negative {
            return Err("negative non-integer literal");
        }
        Ok(format!("({digits} : {})", env.ty(ty)?))
    }

    /// The entity and identity variable of the subject (`None`) or a named
    /// peer / invariant instance.
    fn spec_instance(&self, f: &SpecFrame, instance: &Option<String>) -> R<(String, String)> {
        match instance {
            None => Ok((self.env.entity.to_owned(), f.inst.clone())),
            Some(i) => f.instances.get(i).cloned().ok_or("an instance the specification frame does not name"),
        }
    }

    fn msg(&self, f: &str) -> R<String> {
        let nat = self.env.nat;
        Ok(match f {
            "sender" => "ctx.sender".into(),
            "value" if nat => "(ctx.value).toNat".into(),
            "value" => "ctx.value".into(),
            // When the incoming message was created (P9, C42: `U256`).
            "timestamp" if nat => "(ctx.timestamp).toNat".into(),
            "timestamp" => "ctx.timestamp".into(),
            _ => return Err("msg field"),
        })
    }

    /// `e` as a Prop, for a specification statement (C34): `=`, `≠`, `∧`, `∨`,
    /// `¬` and the order relations, whose operands are ordinary terms; any
    /// other Bool value is `(b = true)`. Bool stays in executable code.
    fn prop(&mut self, e: &TExpr) -> R<String> {
        Ok(match &e.kind {
            TExprKind::Binary(BinOp::And, a, b) => format!("({} ∧ {})", self.prop(a)?, self.prop(b)?),
            TExprKind::Binary(BinOp::Or, a, b) => format!("({} ∨ {})", self.prop(a)?, self.prop(b)?),
            TExprKind::Unary(UnaryOp::Not, a) => format!("(¬{})", self.prop(a)?),
            TExprKind::Binary(op @ (BinOp::Eq | BinOp::Ne), a, b) => {
                let rel = if *op == BinOp::Eq { "=" } else { "≠" };
                let (l, r) = (self.expr(a)?, self.expr(b)?);
                format!("({l} {rel} {r})")
            }
            TExprKind::Binary(BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge, ..) => self.expr(e)?,
            TExprKind::Bool(true) => "True".into(),
            TExprKind::Bool(false) => "False".into(),
            _ => format!("({} = true)", self.expr(e)?),
        })
    }

    /// `sys::` fields. The clock and the block fields are the World's block
    /// (P9): `w.block` in a route, `blk` (the block the route passes) in a
    /// member transform's definition. A specification's starting state is
    /// printed before any world exists; it reads the clock from `ctx`, whose
    /// timestamp the specification sets to the starting block's.
    fn sys(&self, f: &str) -> R<String> {
        let env = self.env;
        let num = |t: String| if env.nat { format!("({t}).toNat") } else { t };
        if f == "origin" {
            return Ok("ctx.origin".into());
        }
        if f == "address" {
            return Ok(format!("({}.address inst)", env.entity));
        }
        let block = if env.transform.is_some() {
            "blk"
        } else if env.spec.is_some_and(|s| s.world.is_none()) {
            return match f {
                "now" | "timestamp" => Ok(num("ctx.timestamp".into())),
                _ => Err("a block field before the specification's world exists"),
            };
        } else {
            "w.block"
        };
        Ok(match f {
            "now" | "timestamp" => num(format!("{block}.timestamp")),
            "chainid" => num(format!("{block}.chainId")),
            "block_number" => num(format!("{block}.number")),
            "balance" if env.transform.is_some() => return Err("a balance read in a member transform"),
            "balance" => num(format!("(w.balances ({}.address inst))", env.entity)),
            _ => return Err("sys field"),
        })
    }

    fn binary(&mut self, op: &BinOp, a: &TExpr, b: &TExpr) -> R<String> {
        let env = self.env;
        let l = self.expr(a)?;
        if matches!(op, BinOp::And | BinOp::Or) {
            let (r, lifted) = self.lazy(b)?;
            return Ok(match (op, lifted) {
                (BinOp::And, true) => self.lift(format!("if {l} then {r} else pure false")),
                (_, true) => self.lift(format!("if {l} then pure true else {r}")),
                (BinOp::And, false) => format!("({l} && {r})"),
                _ => format!("({l} || {r})"),
            });
        }
        let r = self.expr(b)?;
        if matches!(op, BinOp::Eq | BinOp::Ne) {
            let op = if matches!(op, BinOp::Eq) { "==" } else { "!=" };
            return Ok(format!("({l} {op} {r})"));
        }
        let (_, signed) = env.int(&a.ty)?;
        if env.nat && signed && matches!(op, BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor | BinOp::Shl | BinOp::Shr) {
            let amount = || if env.int(&b.ty).is_ok_and(|(_, s)| s) { format!("(Int.toNat {r})") } else { r.clone() };
            return Ok(match op {
                BinOp::BitAnd => format!("(Cambrian.intAnd {l} {r})"),
                BinOp::BitOr => format!("(Cambrian.intOr {l} {r})"),
                BinOp::BitXor => format!("(Cambrian.intXor {l} {r})"),
                BinOp::Shl => format!("({l} <<< {})", amount()),
                _ => format!("({l} >>> {})", amount()),
            });
        }
        let nonzero_literal = matches!(&b.kind, TExprKind::Int { value, .. } if !value.is_zero());
        if env.usize_nat(&a.ty) {
            return Ok(self.usize_binary(op, l, r, nonzero_literal));
        }
        if signed && env.overflow_panic && op == &BinOp::Div {
            let positive_literal = matches!(&b.kind, TExprKind::Int { value, negative: false } if !value.is_zero());
            if !positive_literal {
                return Ok(self.lift(format!("Cambrian.checkedSDivO {l} {r}")));
            }
        }
        let bv_signed = signed && !env.nat;
        // `(← l)` and `(← r)` run in the order they are printed: `a > b` is
        // `b < a` only when at most one of them can fail.
        let ordered = l.contains('←') && r.contains('←');
        Ok(match op {
            BinOp::Gt if bv_signed && ordered => format!("(!({l}.sle {r}))"),
            BinOp::Ge if bv_signed && ordered => format!("(!({l}.slt {r}))"),
            BinOp::Lt if bv_signed => format!("({l}.slt {r})"),
            BinOp::Le if bv_signed => format!("({l}.sle {r})"),
            BinOp::Gt if bv_signed => format!("({r}.slt {l})"),
            BinOp::Ge if bv_signed => format!("({r}.sle {l})"),
            BinOp::Lt => format!("({l} < {r})"),
            BinOp::Le => format!("({l} ≤ {r})"),
            BinOp::Gt => format!("({l} > {r})"),
            BinOp::Ge => format!("({l} ≥ {r})"),
            BinOp::Add | BinOp::Sub | BinOp::Mul if env.overflow_panic && !env.nat => {
                let name = match op {
                    BinOp::Add => "Add",
                    BinOp::Sub => "Sub",
                    _ => "Mul",
                };
                let s = if signed { "S" } else { "" };
                self.lift(format!("Cambrian.checked{s}{name} {l} {r}"))
            }
            BinOp::Add | BinOp::WrappingAdd => format!("({l} + {r})"),
            BinOp::Sub | BinOp::WrappingSub => format!("({l} - {r})"),
            BinOp::Mul | BinOp::WrappingMul => format!("({l} * {r})"),
            BinOp::Div | BinOp::Mod if env.nat || nonzero_literal => match (op, bv_signed) {
                (BinOp::Div, true) => format!("({l}.sdiv {r})"),
                (BinOp::Div, false) => format!("({l} / {r})"),
                (_, true) => format!("({l}.srem {r})"),
                _ => format!("({l} % {r})"),
            },
            BinOp::Div | BinOp::Mod => {
                let name = match (op, signed) {
                    (BinOp::Div, false) => "checkedDiv",
                    (BinOp::Div, true) => "checkedSDiv",
                    (_, false) => "checkedMod",
                    _ => "checkedSRem",
                };
                self.lift(format!("Cambrian.{name} {l} {r}"))
            }
            BinOp::BitAnd => format!("({l} &&& {r})"),
            BinOp::BitOr => format!("({l} ||| {r})"),
            BinOp::BitXor => format!("({l} ^^^ {r})"),
            BinOp::Shl => format!("({l} <<< {r})"),
            BinOp::Shr if bv_signed && env.usize_nat(&b.ty) => format!("({l}.sshiftRight {r})"),
            BinOp::Shr if bv_signed => format!("({l}.sshiftRight ({r}).toNat)"),
            BinOp::Shr => format!("({l} >>> {r})"),
            BinOp::And | BinOp::Or | BinOp::Eq | BinOp::Ne => unreachable!(),
        })
    }

    /// Arithmetic on `usize` operands under BitVec numerics: `Nat` terms
    /// bounded by the 256-bit EVM word.
    fn usize_binary(&mut self, op: &BinOp, l: String, r: String, nonzero_literal: bool) -> String {
        let checked = self.env.overflow_panic;
        match op {
            BinOp::Lt => format!("({l} < {r})"),
            BinOp::Le => format!("({l} ≤ {r})"),
            BinOp::Gt => format!("({l} > {r})"),
            BinOp::Ge => format!("({l} ≥ {r})"),
            BinOp::Add | BinOp::Sub | BinOp::Mul if checked => {
                let name = match op {
                    BinOp::Add => "Add",
                    BinOp::Sub => "Sub",
                    _ => "Mul",
                };
                self.lift(format!("Cambrian.checked{name}Usize {l} {r}"))
            }
            BinOp::Add | BinOp::WrappingAdd => format!("(Cambrian.wrapAddUsize {l} {r})"),
            BinOp::Sub | BinOp::WrappingSub => format!("(Cambrian.wrapSubUsize {l} {r})"),
            BinOp::Mul | BinOp::WrappingMul => format!("(Cambrian.wrapMulUsize {l} {r})"),
            BinOp::Div if nonzero_literal => format!("({l} / {r})"),
            BinOp::Mod if nonzero_literal => format!("({l} % {r})"),
            BinOp::Div => self.lift(format!("Cambrian.checkedDivNat {l} {r}")),
            BinOp::Mod => self.lift(format!("Cambrian.checkedModNat {l} {r}")),
            BinOp::BitAnd => format!("({l} &&& {r})"),
            BinOp::BitOr => format!("({l} ||| {r})"),
            BinOp::BitXor => format!("({l} ^^^ {r})"),
            BinOp::Shl => format!("(({l} <<< {r}) % 2 ^ 256)"),
            BinOp::Shr => format!("({l} >>> {r})"),
            BinOp::And | BinOp::Or | BinOp::Eq | BinOp::Ne => unreachable!(),
        }
    }

    /// The mathematical value of an integer term, as an `Int`.
    fn int_value(&self, t: &str, ty: &Ty) -> R<String> {
        let (_, signed) = self.env.int(ty)?;
        Ok(if self.env.usize_nat(ty) {
            format!("(Int.ofNat {t})")
        } else if signed {
            format!("({t}).toInt")
        } else {
            format!("(Int.ofNat ({t}).toNat)")
        })
    }

    /// A conversion under BitVec numerics that changes the sign or involves
    /// `usize`, through the value: `checked` fails outside the target range.
    fn convert_by_value(&mut self, t: String, from: &Ty, to: &Ty, checked: bool) -> R<String> {
        if self.env.usize_nat(from) && !self.env.int(to)?.1 && !checked {
            let (tb, _) = self.env.int(to)?;
            return Ok(if self.env.usize_nat(to) { t } else { format!("(BitVec.ofNat {tb} {t})") });
        }
        let v = self.int_value(&t, from)?;
        let (tb, ts) = self.env.int(to)?;
        Ok(match (self.env.usize_nat(to), checked) {
            (true, true) => self.lift(format!("Cambrian.checkedCastNat {v}")),
            (true, false) => format!("(BitVec.ofInt 256 {v}).toNat"),
            (false, true) => self.lift(format!("Cambrian.checkedCastInt {tb} {ts} {v}")),
            (false, false) => format!("(BitVec.ofInt {tb} {v})"),
        })
    }

    /// An integer conversion the checker made explicit.
    fn convert(&mut self, c: Conversion, t: String, from: &Ty, to: &Ty) -> R<String> {
        if from == to {
            return Ok(t);
        }
        // `usize` is 256 bits on EVM and `Nat` on Lean, so an unsigned value
        // always fits.
        if !self.env.nat && matches!(to, Ty::Scalar(Scalar::Usize)) && matches!(from, Ty::Scalar(Scalar::UInt(_))) {
            return Ok(format!("({t}).toNat"));
        }
        let ((fb, fs), (tb, ts)) = (self.env.int(from)?, self.env.int(to)?);
        if self.env.nat {
            return Ok(nat_sign_change(t, fs, ts));
        }
        // A checked `std::math` result wraps like any arithmetic outside
        // `overflow-panic`.
        let c = if c == Conversion::Check && !self.env.overflow_panic { Conversion::Truncate } else { c };
        if self.env.usize_nat(from) || self.env.usize_nat(to) {
            return self.convert_by_value(t, from, to, c == Conversion::Check);
        }
        if fb == tb && (fs == ts || c != Conversion::Check) {
            return Ok(t);
        }
        Ok(match c {
            Conversion::Widen if fs && ts => format!("(({t}).signExtend {tb})"),
            Conversion::Widen | Conversion::Truncate if !fs || tb < fb => {
                format!("(Cambrian.castWidth {tb} {t})")
            }
            Conversion::Truncate => format!("(({t}).signExtend {tb})"),
            Conversion::Check if !fs && !ts && tb < fb => {
                self.lift(format!("Cambrian.checkedCastWidth {tb} {t}"))
            }
            _ => self.convert_by_value(t, from, to, true)?,
        })
    }

    fn cast(&mut self, c: ExplicitCast, t: String, from: &Ty, to: &Ty) -> R<String> {
        let nat = self.env.nat;
        Ok(match c {
            ExplicitCast::EraseAddressEntity | ExplicitCast::RetypeAddress | ExplicitCast::Identity => t,
            ExplicitCast::Integer { source_bits, source_signed, target_bits, target_signed } => {
                let _ = source_bits;
                if nat {
                    nat_sign_change(t, source_signed, target_signed)
                } else if c.integer_is_lossless() == Some(true) {
                    self.convert(Conversion::Widen, t, from, to)?
                } else if !source_signed && !target_signed && !self.env.usize_nat(from) && !self.env.usize_nat(to) {
                    self.lift(format!("Cambrian.checkedCastWidth {target_bits} {t}"))
                } else {
                    self.convert_by_value(t, from, to, true)?
                }
            }
            ExplicitCast::BooleanToInteger { .. } => {
                let ty = self.env.ty(to)?;
                format!("(if {t} then (1 : {ty}) else (0 : {ty}))")
            }
            ExplicitCast::IntegerToFixedWord { word_bits, .. } => {
                let (_, signed) = self.env.int(from)?;
                if signed {
                    return Err("signed integer to fixed bytes");
                }
                match (nat, word_bits) {
                    (true, 256) => t,
                    (true, _) => format!("(BitVec.ofNat {word_bits} {t})"),
                    (false, _) => format!("(Cambrian.castWidth {word_bits} {t})"),
                }
            }
            ExplicitCast::FixedWordToInteger { word_bits, target_bits } => match (nat, word_bits) {
                (true, 256) => t,
                (true, _) => format!("({t}).toNat"),
                (false, _) if target_bits >= word_bits => format!("(Cambrian.castWidth {target_bits} {t})"),
                (false, _) => self.lift(format!("Cambrian.checkedCastWidth {target_bits} {t}")),
            },
            ExplicitCast::IntegerToAddress { .. } => {
                let (_, signed) = self.env.int(from)?;
                if signed {
                    return Err("signed integer to address");
                }
                if nat {
                    format!("(BitVec.ofNat 160 {t})")
                } else {
                    format!("(Cambrian.castWidth 160 {t})")
                }
            }
            ExplicitCast::AddressToInteger { target_bits } => match nat {
                true => format!("({t}).toNat"),
                false if target_bits >= crate::ir::cast::EVM_ADDRESS_BITS => {
                    format!("(Cambrian.castWidth {target_bits} {t})")
                }
                false => self.lift(format!("Cambrian.checkedCastWidth {target_bits} {t}")),
            },
        })
    }
}

fn part_ctor((dynamic, bytes): &(bool, String)) -> String {
    if *dynamic {
        format!("Cambrian.AbiTuplePart.dynamicPart {bytes}")
    } else {
        format!("Cambrian.AbiTuplePart.staticPart {bytes}")
    }
}

/// `nat` numerics: unsigned integers are `Nat`, signed ones `Int`, widths
/// are not modelled.
fn nat_sign_change(t: String, from_signed: bool, to_signed: bool) -> String {
    match (from_signed, to_signed) {
        (false, true) => format!("(Int.ofNat {t})"),
        (true, false) => format!("(Int.toNat {t})"),
        _ => t,
    }
}

/// A specification expression as a Lean term (P11b-6e-4), or why the frame
/// cannot print it (a term that would need a nested action, or a form with no
/// specification reading yet).
#[allow(clippy::too_many_arguments)]
pub(crate) fn print_spec_term(
    e: &TExpr,
    program: &crate::ast::Program,
    entity: &str,
    bindings: &[Binding],
    nat: bool,
    overflow_panic: bool,
    failing_pures: &HashSet<String>,
    frame: &SpecFrame,
) -> R<String> {
    let identity: Vec<String> = program
        .entities
        .iter()
        .find(|x| x.name == entity)
        .map(|x| x.members.iter().filter(|m| m.is_identity).map(|m| m.name.clone()).collect())
        .unwrap_or_default();
    let env = Env { program, entity, identity: &identity, bindings, nat, overflow_panic, failing_pures, spec: Some(frame), transform: None, inline_init: false };
    let mut p = Printer::new(&env);
    let t = p.expr(e)?;
    if p.lifted {
        return Err("a term that can fail");
    }
    Ok(t)
}

/// A specification predicate as a Prop (C34), through the same frame as
/// [`print_spec_term`].
#[allow(clippy::too_many_arguments)]
pub(crate) fn print_spec_prop(
    e: &TExpr,
    program: &crate::ast::Program,
    entity: &str,
    bindings: &[Binding],
    nat: bool,
    overflow_panic: bool,
    failing_pures: &HashSet<String>,
    frame: &SpecFrame,
) -> R<String> {
    let identity: Vec<String> = program
        .entities
        .iter()
        .find(|x| x.name == entity)
        .map(|x| x.members.iter().filter(|m| m.is_identity).map(|m| m.name.clone()).collect())
        .unwrap_or_default();
    let env = Env { program, entity, identity: &identity, bindings, nat, overflow_panic, failing_pures, spec: Some(frame), transform: None, inline_init: false };
    let mut p = Printer::new(&env);
    let t = p.prop(e)?;
    if !p.lifted {
        return Ok(t);
    }
    // A predicate that fails only through route queries holds when every
    // query it evaluates succeeds and its value is `true`: on EVM a reverting
    // query fails the check. Any other failure stays L19's.
    frame.queries_total.set(true);
    let mut total = Printer::new(&env);
    let other = total.prop(e).map(|_| total.lifted);
    frame.queries_total.set(false);
    if other != Ok(false) {
        return Err("a term that can fail");
    }
    let mut b = Printer::new(&env);
    let term = b.expr(e)?;
    Ok(format!(
        "(Cambrian.RouteResult.okAnd (do pure ({term} : Bool) : Cambrian.RouteResult Bool) (fun b => b = true))"
    ))
}

/// Whether the Lean frame prints a specification predicate (an invariant
/// `check`, an `expect` condition) through [`print_spec_prop`]: as
/// [`spec_term_status`], except that a route query that can fail is part of
/// the predicate's statement rather than L19's.
#[allow(clippy::too_many_arguments)]
pub(crate) fn spec_prop_status(
    e: &TExpr,
    program: &crate::ast::Program,
    entity: &str,
    bindings: &[Binding],
    nat: bool,
    overflow_panic: bool,
    failing_pures: &HashSet<String>,
    trace: bool,
) -> R<()> {
    let frame = dry_run_frame(e, program, nat, overflow_panic, trace);
    print_spec_prop(e, program, entity, bindings, nat, overflow_panic, failing_pures, &frame).map(|_| ())
}

/// Whether the Lean frame prints a specification expression, and why not:
/// `Err("a term that can fail")` is L19's fact, any other reason is X01. A
/// dry run with placeholder names; `trace` says whether `trace::` reads are
/// in scope (a single-instance invariant).
#[allow(clippy::too_many_arguments)]
pub(crate) fn spec_term_status(
    e: &TExpr,
    program: &crate::ast::Program,
    entity: &str,
    bindings: &[Binding],
    nat: bool,
    overflow_panic: bool,
    failing_pures: &HashSet<String>,
    trace: bool,
) -> R<()> {
    let frame = dry_run_frame(e, program, nat, overflow_panic, trace);
    print_spec_term(e, program, entity, bindings, nat, overflow_panic, failing_pures, &frame).map(|_| ())
}

fn dry_run_frame(e: &TExpr, program: &crate::ast::Program, nat: bool, overflow_panic: bool, trace: bool) -> SpecFrame {
    let settings = crate::analysis::LeanSettings { predictable: false, overflow_panic, nat };
    let mut instances = std::collections::HashMap::new();
    e.any(&mut |n| {
        let (inst, route) = match &n.kind {
            TExprKind::Observed { instance: Some(i), .. } => (Some(i), None),
            TExprKind::Call(Callee::Route { instance: Some(i), route }, _) => (Some(i), Some(route)),
            _ => (None, None),
        };
        if let Some(i) = inst {
            // The frame does not know the instance's entity: for a query,
            // take an entity declaring the route, one whose route can fail
            // first, so the dry run sees the failure the statement would.
            let declares = |x: &&crate::ast::Entity| {
                route.is_some_and(|r| x.routes.iter().any(|y| y.name == *r && !crate::ast::is_init_route(y)))
            };
            let fails = |x: &&crate::ast::Entity| {
                x.routes.iter().any(|y| {
                    route.is_some_and(|r| y.name == *r)
                        && !crate::ast::is_init_route(y)
                        && crate::analysis::lean_route_fail_mode(program, x, y, settings)
                })
            };
            let ent = program
                .entities
                .iter()
                .find(fails)
                .or_else(|| program.entities.iter().find(declares))
                .or_else(|| program.entities.first())
                .map(|x| x.name.clone())
                .unwrap_or_default();
            if route.is_some() || !instances.contains_key(i) {
                instances.insert(i.clone(), (ent, format!("{i}_inst")));
            }
        }
        false
    });
    SpecFrame {
        names: std::collections::HashMap::new(),
        state: "s".into(),
        instances,
        storage_instances: std::collections::HashSet::new(),
        world: Some("w".into()),
        inst: "inst".into(),
        trace_acc: trace.then(|| "acc".into()),
        queries_total: Default::default(),
    }
}

/// The body of a program `pure fn` from the checked IR (P11b-6f): a plain term,
/// or, when the definition returns `RouteResult` (`fail`), a `do` block whose
/// nested actions are the failing calls and operations.
pub(crate) fn print_pure_fn_body(
    program: &crate::ast::Program,
    f: &crate::ir::checked::CheckedFn,
    nat: bool,
    overflow_panic: bool,
    failing_pures: &HashSet<String>,
    fail: bool,
) -> R<String> {
    let env = Env { program, entity: "", identity: &[], bindings: &f.bindings, nat, overflow_panic, failing_pures, spec: None, transform: None, inline_init: false };
    let mut p = Printer::new(&env);
    let term = p.expr(&f.body)?;
    Ok(match (fail, p.lifted) {
        (true, true) => format!("do pure ({term})"),
        (true, false) => format!("pure ({term})"),
        (false, false) => term,
        (false, true) => return Err("a body that can fail in a definition that cannot"),
    })
}

/// A closed term from the checked IR (P11b-6f): an entity constant's value or
/// a member's default. Neither can fail (E31 evaluates constants; a default
/// is a value), so the term is plain.
pub(crate) fn print_closed_term(
    program: &crate::ast::Program,
    entity: &str,
    bindings: &[Binding],
    value: &TExpr,
    nat: bool,
    overflow_panic: bool,
    failing_pures: &HashSet<String>,
) -> R<String> {
    let env = Env { program, entity, identity: &[], bindings, nat, overflow_panic, failing_pures, spec: None, transform: None, inline_init: false };
    let mut p = Printer::new(&env);
    let term = p.expr(value)?;
    if p.lifted {
        return Err("a constant or default that can fail");
    }
    Ok(term)
}

/// Whether a `pure fn`'s checked body prints a nested action, given which of
/// its callees fail.
pub(crate) fn pure_fn_body_lifts(
    program: &crate::ast::Program,
    f: &crate::ir::checked::CheckedFn,
    nat: bool,
    overflow_panic: bool,
    failing_pures: &HashSet<String>,
) -> R<bool> {
    let env = Env { program, entity: "", identity: &[], bindings: &f.bindings, nat, overflow_panic, failing_pures, spec: None, transform: None, inline_init: false };
    let mut p = Printer::new(&env);
    p.expr(&f.body)?;
    Ok(p.lifted)
}
