// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! The checker: AST constants, selected pure functions and selected routes to
//! [`TypedProgram`].
//!
//! Node types follow the language's typing rules: operands widen to a common
//! type, an untyped literal takes its peer's type, and an operator never
//! narrows. A value reaches a wider slot (a parameter, a result, a typed
//! `let`) through an explicit [`Conversion`].

use super::{
    Arm, ArmPattern, Binder, Binding, BindingId, Callee, CheckedConst, CheckedDefault, CheckedFn, Collect, Conversion,
    Fold, Iter, PureFnRef, Stage, StateVersion, TExpr, TExprKind, TypedProgram, Unselected,
    UnselectedRoute,
};
use crate::analysis::builtin_registry::{context_field_ty, signature, ArgShape, BuiltinId, EvmFn, MathFn};
use crate::ast::{
    BinOp, Expr, ExprId, ExprKind, MatchPattern, Pattern, Program, PureFn, Span, Type, UnaryOp,
};
use crate::ir::cast::ExplicitCast;
use crate::ir::scoped_types::ScopedTypes;
use crate::ir::ty::{DeclarationScope, NominalKind, Scalar, Ty};
use crate::target::Domain;
use cambrian_core::U256;
use std::cell::RefCell;
use std::collections::{HashMap, HashSet};

mod route;
mod spec;

pub use spec::check_specs;

#[derive(Debug, Clone, PartialEq)]
pub struct CheckError {
    /// `Y01`…`Y05` (type errors), `X01` (no Solidity lowering) or `E31`
    /// (constant evaluation); see `LANGUAGE.md`, "Validation Rule Reference".
    pub code: &'static str,
    /// `Lib::name`, `name`, or `Owner::CONST`.
    pub owner: String,
    pub span: Option<Span>,
    pub message: String,
}

pub fn check_program(program: &Program, domain: Domain) -> TypedProgram {
    let mut out = TypedProgram {
        domain,
        constants: Vec::new(),
        defaults: Vec::new(),
        pure_fns: Vec::new(),
        unselected: Vec::new(),
        routes: Vec::new(),
        unselected_routes: Vec::new(),
        errors: Vec::new(),
        total_fns: HashSet::new(),
    };
    let owners = program
        .entities
        .iter()
        .map(|e| (DeclarationScope::Entity(e.name.clone()), &e.constants, None))
        .chain(program.libraries.iter().map(|l| {
            (
                DeclarationScope::Library(l.name.clone()),
                &l.constants,
                Some(l.name.as_str()),
            )
        }));
    for (scope, constants, library) in owners {
        for c in constants {
            let owner = match &scope {
                DeclarationScope::Entity(n) | DeclarationScope::Library(n) => {
                    format!("{n}::{}", c.name)
                }
                DeclarationScope::Program => c.name.clone(),
            };
            let mut checker = Checker::new(program, domain, scope.clone(), library);
            let result = checker
                .types
                .resolve(&c.ty)
                .ok_or_else(|| {
                    checker.error("Y02", c.value.id, format!("unknown type `{}`", crate::pretty::fmt_type(&c.ty)))
                })
                .and_then(|ty| Ok((checker.check_against(&c.value, &ty)?, ty)));
            match result {
                Ok((value, ty)) => out.constants.push(CheckedConst {
                    owner: scope.clone(),
                    name: c.name.clone(),
                    ty,
                    value,
                }),
                Err(message) => out.errors.push(CheckError { owner, ..message }),
            }
        }
    }
    for entity in &program.entities {
        for m in &entity.members {
            let Some(value) = &m.default_value else { continue };
            let zero = matches!(value.kind, ExprKind::None | ExprKind::EmptyCollection);
            let mut checker = Checker::new(program, domain, DeclarationScope::Entity(entity.name.clone()), None);
            checker.context_reads = true;
            let Some(ty) = checker.types.resolve(&m.ty) else { continue };
            if matches!(value.kind, ExprKind::EmptyCollection) && matches!(ty, Ty::Map(..)) {
                continue;
            }
            match checker.check_against(value, &ty) {
                Ok(value) => out.defaults.push(CheckedDefault {
                    entity: entity.name.clone(),
                    member: m.name.clone(),
                    value,
                    bindings: checker.bindings,
                    zero,
                }),
                Err(e) => out.errors.push(CheckError {
                    owner: format!("{}::{}", entity.name, m.name),
                    ..e
                }),
            }
        }
    }
    let fns = program.pure_fns.iter().map(|f| (None, f)).chain(
        program
            .libraries
            .iter()
            .flat_map(|l| l.pure_fns.iter().map(move |f| (Some(l.name.as_str()), f))),
    );
    for (library, pf) in fns {
        if let Err(reason) = super::select_pure_fn(program, library, pf) {
            out.unselected.push(Unselected {
                library: library.map(str::to_owned),
                name: pf.name.clone(),
                reason,
            });
            continue;
        }
        match check_pure_fn(program, domain, library, pf) {
            Ok(f) => out.pure_fns.push(f),
            Err(e) => out.errors.push(CheckError {
                owner: match library {
                    Some(l) => format!("{l}::{}", pf.name),
                    None => pf.name.clone(),
                },
                ..e
            }),
        }
    }
    loop {
        let more: Vec<PureFnRef> = out
            .pure_fns
            .iter()
            .map(|f| PureFnRef {
                library: f.library.clone(),
                name: f.name.clone(),
            })
            .filter(|r| !out.total_fns.contains(r))
            .filter(|r| {
                let f = out.pure_fn(r.library.as_deref(), &r.name).unwrap();
                super::cannot_fail(&f.body, &out.total_fns)
            })
            .collect();
        if more.is_empty() {
            break;
        }
        out.total_fns.extend(more);
    }
    for entity in &program.entities {
        for r in &entity.routes {
            if let Err(reason) = super::select_route(program, entity, r) {
                out.unselected_routes.push(UnselectedRoute {
                    entity: entity.name.clone(),
                    name: r.name.clone(),
                    reason,
                });
                continue;
            }
            match route::check_route(program, domain, entity, r) {
                Ok(checked) => out.routes.push(checked),
                Err(e) => out.errors.push(CheckError {
                    owner: format!("{}::{}", entity.name, r.name),
                    ..e
                }),
            }
        }
    }
    out
}

/// One route, when the selection rule takes it and it checks.
pub fn check_one_route(
    program: &Program,
    domain: Domain,
    entity: &crate::ast::Entity,
    route: &crate::ast::Route,
) -> Option<super::CheckedRoute> {
    super::select_route(program, entity, route).ok()?;
    route::check_route(program, domain, entity, route).ok()
}

fn check_pure_fn(
    program: &Program,
    domain: Domain,
    library: Option<&str>,
    pf: &PureFn,
) -> Result<CheckedFn, CheckError> {
    let scope = library.map_or(DeclarationScope::Program, |l| {
        DeclarationScope::Library(l.to_owned())
    });
    let mut c = Checker::new(program, domain, scope, library);
    let mut params = Vec::new();
    for p in &pf.params {
        let ty = c.types.resolve(&p.ty).ok_or_else(|| {
            c.error(
                "Y02",
                pf.body.id,
                format!("unknown type of parameter `{}`", p.name),
            )
        })?;
        params.push(c.bind(&p.name, ty.clone()));
    }
    let result = c
        .types
        .resolve(&pf.return_type)
        .ok_or_else(|| c.error("Y02", pf.body.id, "unknown result type".into()))?;
    let body = c.check_result(&pf.body, &result)?;
    Ok(CheckedFn {
        library: library.map(str::to_owned),
        name: pf.name.clone(),
        params,
        result,
        body,
        bindings: c.bindings,
        let_bindings: c.let_bindings,
    })
}

/// An untyped integer literal (possibly folded), not yet given a type.
#[derive(Debug, Clone, Copy)]
struct Lit {
    id: ExprId,
    value: U256,
    negative: bool,
    /// A use of a literal-valued `let` whose type its uses decide (C3).
    binding: Option<BindingId>,
}

enum Value {
    Typed(TExpr),
    Lit(Lit),
}

struct Scoped {
    name: String,
    id: BindingId,
}

/// The route a body belongs to: its entity's members are state places.
struct RouteScope<'a> {
    entity: &'a crate::ast::Entity,
    members: Vec<(String, Ty)>,
}

struct Checker<'a> {
    route: Option<RouteScope<'a>>,
    program: &'a Program,
    domain: Domain,
    types: ScopedTypes<'a>,
    library: Option<&'a str>,
    bindings: Vec<Binding>,
    let_bindings: Vec<BindingId>,
    scope: Vec<Scoped>,
    /// Set in the conditions the AST rule V20 visits (route-level `where`,
    /// action `if`s), where V20 reports a member address compared with `""`.
    v20: bool,
    /// Literal-valued `let`s in scope whose type is not fixed yet, with their value.
    pending: HashMap<BindingId, Lit>,
    /// The type the first typed use gave each pending `let`.
    settled: RefCell<HashMap<BindingId, Ty>>,
    /// Transform `let`s naming a nested storage map (`StorageOp::Alias`): the
    /// scope depth they were bound at and the map they read.
    aliases: Vec<(usize, String, TExpr)>,
    /// The slot a `std::math` call is checked against: a call whose operands
    /// are all literals takes its carrier `T` from that use (C3).
    use_ty: Option<Ty>,
    /// In a specification: the peers and invariant instances in scope, by
    /// name, with their entity. A member name then reads the observed state.
    spec_peers: Option<HashMap<String, String>>,
    /// A member default: it runs in the init route, so it reads `msg::` /
    /// `sys::` like one.
    context_reads: bool,
    /// In an invariant: its `derived` queries, with parameter and result types.
    spec_queries: HashMap<String, (Vec<Ty>, Ty)>,
    /// The roots of the `@macro(..)` expansions checked so far.
    macro_roots: HashMap<ExprId, super::MacroRoot>,
    /// In an invariant's `check`s: its action parameter names, which are not
    /// in scope there (named in the Y02 an unknown name gets).
    action_params: Vec<String>,
}

fn magnitude(value: U256) -> Ty {
    if !value.fits_u128() {
        Ty::U256
    } else if value.lo > u128::from(u64::MAX) {
        Ty::uint(128)
    } else {
        Ty::uint(64)
    }
}

/// Smallest whole-byte unsigned type holding `value` (solc's literal mobile type).
fn mobile(value: U256) -> Ty {
    let bits = 256 - value.leading_zeros() as u16;
    Ty::uint(bits.div_ceil(8).max(1) * 8)
}

fn fits(value: U256, negative: bool, bits: u16, signed: bool) -> bool {
    if value.is_zero() {
        return true;
    }
    let used = 256 - value.leading_zeros() as u16;
    match (negative, signed) {
        (true, false) => false,
        (false, false) => used <= bits,
        (false, true) => used < bits,
        // -2^(bits-1) is the only negative value using `bits` bits.
        (true, true) => used < bits || value == U256::ONE << u32::from(bits - 1),
    }
}

/// Folds an operator over two untyped literals. `Ok(None)` leaves the operator
/// to be typed (negative operands, inexact division, comparisons); `Err` is a
/// constant-evaluation error.
fn fold(op: &BinOp, a: Lit, b: Lit, id: ExprId) -> Result<Option<Lit>, &'static str> {
    const OVERFLOW: &str = "integer literal arithmetic overflows 256 bits";
    if a.negative || b.negative {
        return Ok(None);
    }
    let (x, y) = (a.value, b.value);
    let mut negative = false;
    let value = match op {
        BinOp::Add => {
            let r = x.wrapping_add(y);
            if r < x {
                return Err(OVERFLOW);
            }
            r
        }
        BinOp::Sub if x >= y => x - y,
        BinOp::Sub => {
            negative = true;
            y - x
        }
        BinOp::Mul if x.is_zero() => x,
        BinOp::Mul => {
            let r = x.wrapping_mul(y);
            if r / x != y {
                return Err(OVERFLOW);
            }
            r
        }
        BinOp::Div | BinOp::Mod if y.is_zero() => {
            return Err(if *op == BinOp::Div { "division by zero" } else { "remainder by zero" });
        }
        BinOp::Div if (x % y).is_zero() => x / y,
        BinOp::Mod => x % y,
        BinOp::BitAnd => x & y,
        BinOp::BitOr => x | y,
        BinOp::BitXor => x ^ y,
        BinOp::Shl if x.is_zero() => x,
        BinOp::Shl => {
            if y >= U256::from(256u16) || ((x << y) >> y) != x {
                return Err(OVERFLOW);
            }
            x << y
        }
        BinOp::Shr if y < U256::from(256u16) => x >> y,
        BinOp::Shr => U256::ZERO,
        _ => return Ok(None),
    };
    Ok(Some(Lit {
        id,
        value,
        negative,
        binding: None,
    }))
}

fn callee_name(e: &Expr) -> String {
    match &e.kind {
        ExprKind::NamespacedCall { namespace, name, .. } => format!("{namespace}::{name}"),
        ExprKind::MethodCall(_, name, _) => format!(".{name}()"),
        _ => crate::pretty::fmt_expr(e),
    }
}

/// Non-integer types solc orders with `<` / `>`.
fn ordered(ty: &Ty) -> bool {
    matches!(ty, Ty::Scalar(Scalar::Pubkey | Scalar::BytesN(_)))
}

/// `""` where an address is expected (C22).
pub(crate) const EMPTY_STRING_ADDRESS: &str =
    "`\"\"` is a string, not an address; write the zero address as `0 as address`";

const EMPTY_MAP_VALUE: &str =
    "`{}` as a map value has no lowering here; an empty map is only a whole member reset (`in r() => {}`)";
const VEC_OF_TUPLES: &str = "a `Vec` of tuples has no Solidity lowering; use a `Vec` of records";
const MAP_RESULT_COMPANIONS: &str =
    "a map returned by a `pure fn` carries no existence or key companions on EVM; index it with `[k]`, or pass the map it came from";

/// A member, a map parameter, or a row of one: a map with storage companions
/// (`_exists`, and `_inner_exists` for the row).
fn map_place(m: &TExpr) -> bool {
    let root = |m: &TExpr| {
        matches!(m.kind, TExprKind::State { .. } | TExprKind::Observed { .. } | TExprKind::Local(_))
    };
    match &m.kind {
        TExprKind::MapRead(base, _) => root(base),
        _ => root(m),
    }
}

fn is_address(ty: &Ty) -> bool {
    matches!(ty, Ty::Scalar(Scalar::Address) | Ty::TypedAddress(_))
}

/// Ordered comparison on addresses, which have no order (C2).
pub(crate) fn address_order_message(op: &BinOp) -> String {
    let op = crate::pretty::fmt_binop(op);
    format!("addresses have no order, so `{op}` is not defined on them; compare their numeric values with `(a as U256) {op} (b as U256)`")
}

fn is_cmp(op: &BinOp) -> bool {
    matches!(
        op,
        BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge
    )
}

/// `main` prints a `match` as a ternary chain (solc typing) only when every arm
/// body is one of these; otherwise it hoists into a temporary.
fn simple_match(subject: &Expr, arms: &[crate::ast::MatchArm]) -> bool {
    crate::codegen::std_str::parse_str_meta_from_expr(subject).is_none()
        && arms.iter().all(|a| {
            matches!(
                a.body.kind,
                ExprKind::IntLiteral(_)
                    | ExprKind::BoolLiteral(_)
                    | ExprKind::Ident(_)
                    | ExprKind::EnumVariant(..)
            )
        })
}

/// Whether `main` needs statements (and so a temporary) to print `e`.
fn hoists(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Let(..) => true,
        ExprKind::Match(s, arms) => !simple_match(s, arms) || hoists(s),
        ExprKind::If(c, t, f) => hoists(c) || hoists(t) || f.as_deref().is_some_and(hoists),
        ExprKind::BinOp(l, _, r) => hoists(l) || hoists(r),
        ExprKind::UnaryOp(_, x)
        | ExprKind::Cast(x, _)
        | ExprKind::Some(x)
        | ExprKind::FieldAccess(x, _) => hoists(x),
        ExprKind::Tuple(xs) | ExprKind::FnCall(_, xs) | ExprKind::EnumVariantWithData(_, _, xs) => {
            xs.iter().any(hoists)
        }
        ExprKind::NamespacedCall { args, .. } => args.iter().any(hoists),
        ExprKind::MethodCall(r, _, xs) => hoists(r) || xs.iter().any(hoists),
        ExprKind::Index(m, k) => hoists(m) || hoists(k),
        ExprKind::RecordConstruct(_, fs) => fs.iter().any(|(_, v)| hoists(v)),
        ExprKind::RecordUpdate(_, fs) => fs.iter().any(|(_, v)| hoists(v)),
        _ => false,
    }
}

type R<T> = Result<T, CheckError>;

impl<'a> Checker<'a> {
    fn new(
        program: &'a Program,
        domain: Domain,
        scope: DeclarationScope,
        library: Option<&'a str>,
    ) -> Self {
        Checker {
            route: None,
            program,
            domain,
            types: ScopedTypes::new(program, scope),
            library,
            bindings: Vec::new(),
            let_bindings: Vec::new(),
            scope: Vec::new(),
            v20: false,
            pending: HashMap::new(),
            settled: RefCell::new(HashMap::new()),
            aliases: Vec::new(),
            use_ty: None,
            spec_peers: None,
            context_reads: false,
            spec_queries: HashMap::new(),
            macro_roots: HashMap::new(),
            action_params: Vec::new(),
        }
    }

    fn error(&self, code: &'static str, id: ExprId, message: String) -> CheckError {
        CheckError {
            code,
            owner: String::new(),
            span: id.span(),
            message,
        }
    }

    fn int(&self, ty: &Ty) -> Option<(u16, bool)> {
        ty.integer(self.domain)
    }

    fn bind(&mut self, name: &str, ty: Ty) -> BindingId {
        let id = BindingId(self.bindings.len() as u32);
        self.bindings.push(Binding {
            name: name.to_owned(),
            ty,
        });
        self.scope.push(Scoped {
            name: name.to_owned(),
            id,
        });
        id
    }

    fn lookup(&self, name: &str) -> Option<&Scoped> {
        self.scope.iter().rev().find(|s| s.name == name)
    }

    fn implicit(&self, from: &Ty, to: &Ty) -> bool {
        if matches!((from, to), (Ty::TypedAddress(_), Ty::Scalar(Scalar::Address))) {
            return true;
        }
        match (self.int(from), self.int(to)) {
            (Some((fb, fs)), Some((tb, ts))) => (fs == ts && tb >= fb) || (!fs && ts && tb > fb),
            _ => from == to,
        }
    }

    fn common(&self, a: &Ty, b: &Ty) -> Option<Ty> {
        if a == b {
            return Some(a.clone());
        }
        match (self.implicit(a, b), self.implicit(b, a)) {
            (true, true) => Some(if *a == Ty::Scalar(Scalar::Usize) {
                b.clone()
            } else {
                a.clone()
            }),
            (true, false) => Some(b.clone()),
            (false, true) => Some(a.clone()),
            (false, false) => None,
        }
    }

    /// The type an integer operator computes in (`LANGUAGE.md`, "Automatic Type
    /// Widening"). Mixed-sign arithmetic uses the Rule 2 carrier
    /// `max(2 × unsigned width, signed width)`, which exists up to 128 bits;
    /// mixed comparisons use `int256`, which holds every unsigned value below
    /// 256 bits.
    fn operator_carrier(&self, op: &BinOp, a: &Ty, b: &Ty) -> Option<Ty> {
        if let Some(c) = self.common(a, b) {
            return Some(c);
        }
        let ((ab, asg), (bb, bsg)) = (self.int(a)?, self.int(b)?);
        if asg == bsg {
            return None;
        }
        let (unsigned, signed) = if asg { (bb, ab) } else { (ab, bb) };
        if is_cmp(op) {
            return (unsigned < 256).then(|| Ty::int(256));
        }
        let bits = (2 * unsigned).max(signed);
        (bits <= 128).then(|| Ty::int(bits))
    }

    fn node(id: ExprId, ty: Ty, kind: TExprKind) -> TExpr {
        TExpr { id, ty, kind }
    }

    /// The function result slot. `main` converts an integer returned as an
    /// `address` (keeping the low 160 bits).
    fn check_result(&mut self, e: &Expr, target: &Ty) -> R<TExpr> {
        match (&e.kind, target) {
            (ExprKind::Tuple(xs), Ty::Tuple(ts)) if xs.len() == ts.len() => {
                let items = xs
                    .iter()
                    .zip(ts)
                    .map(|(x, t)| self.check_result(x, t))
                    .collect::<R<Vec<_>>>()?;
                return Ok(Self::node(e.id, target.clone(), TExprKind::Tuple(items)));
            }
            (ExprKind::Let(p, v, body), _) => {
                if let Ok(body) = self.map_alias_let(p, v, |c| c.check_result(body, target))? {
                    return Ok(body);
                }
                let wild = Pattern::Wildcard;
                let swapped = self.discarded_value(p, v, |n| crate::ir::place::mentions(body, n));
                let (p, v) = match &swapped {
                    Some(x) => (&wild, x),
                    None => (p, &**v),
                };
                let depth = self.scope.len();
                let (binder, value) = self.let_binding(p, v)?;
                let body = self.check_result(body, target);
                self.scope.truncate(depth);
                let value = self.close_let(&binder, value)?;
                let body = body?;
                return Ok(Self::node(
                    e.id,
                    target.clone(),
                    TExprKind::Let {
                        binder,
                        value: Box::new(value),
                        body: Box::new(body),
                    },
                ));
            }
            (ExprKind::If(c, t, Some(f)), Ty::Tuple(_)) if !hoists(e) => {
                let c = self.check_against(c, &Ty::BOOL)?;
                let t = self.check_result(t, target)?;
                let f = self.check_result(f, target)?;
                return Ok(Self::node(
                    e.id,
                    target.clone(),
                    TExprKind::If(Box::new(c), Box::new(t), Box::new(f)),
                ));
            }
            _ => {}
        }
        let address = self.domain == Domain::Evm
            && matches!(target, Ty::Scalar(Scalar::Address) | Ty::TypedAddress(_));
        if !address {
            return self.check_against(e, target);
        }
        if matches!(&e.kind, ExprKind::StringLiteral(s) if s.is_empty()) {
            return Err(self.error("Y01", e.id, EMPTY_STRING_ADDRESS.into()));
        }
        match self.infer(e)? {
            Value::Typed(t) if matches!(self.int(&t.ty), Some((_, false))) => {
                let source_bits = self.int(&t.ty).unwrap().0;
                Ok(Self::node(
                    ExprId::derived_from(t.id),
                    target.clone(),
                    TExprKind::Cast(ExplicitCast::IntegerToAddress { source_bits }, Box::new(t)),
                ))
            }
            v => self.against(v, target),
        }
    }

    fn finalize(&self, lit: Lit, target: &Ty) -> R<TExpr> {
        if let Some(b) = lit.binding {
            let local = |ty: &Ty| Self::node(lit.id, ty.clone(), TExprKind::Local(b));
            let settled = self.settled.borrow().get(&b).cloned();
            return match settled {
                Some(ty) => self.coerce(local(&ty), target),
                None => {
                    self.finalize(Lit { binding: None, ..lit }, target).map_err(|e| {
                        let name = &self.bindings[b.0 as usize].name;
                        let value = if lit.negative { format!("-{}", lit.value) } else { lit.value.to_string() };
                        CheckError {
                            message: format!(
                                "`{name}` is the literal `{value}`, which takes its type `{target}` from this use and does not fit it"
                            ),
                            ..e
                        }
                    })?;
                    self.settled.borrow_mut().insert(b, target.clone());
                    Ok(local(target))
                }
            };
        }
        if self.domain == Domain::Evm
            && matches!(target, Ty::Scalar(Scalar::Address) | Ty::TypedAddress(_))
        {
            if lit.negative || !fits(lit.value, false, 160, false) {
                return Err(self.error("Y01", lit.id, "integer literal does not fit an address (160 bits)".into()));
            }
            return Ok(Self::node(
                lit.id,
                target.clone(),
                TExprKind::Int {
                    value: lit.value,
                    negative: false,
                },
            ));
        }
        if let Ty::Scalar(Scalar::BytesN(n)) = target {
            if lit.negative || !fits(lit.value, false, u16::from(*n) * 8, false) {
                return Err(self.error("Y01", lit.id, format!("integer literal does not fit `{target}`")));
            }
            return Ok(Self::node(
                lit.id,
                target.clone(),
                TExprKind::Int {
                    value: lit.value,
                    negative: false,
                },
            ));
        }
        let Some((bits, signed)) = self.int(target) else {
            return Err(self.error(
                "Y01",
                lit.id,
                format!("expected `{target}`, found an integer literal"),
            ));
        };
        if !fits(lit.value, lit.negative, bits, signed) {
            return Err(self.error("Y01", lit.id, format!("integer literal does not fit `{target}`")));
        }
        Ok(Self::node(
            lit.id,
            target.clone(),
            TExprKind::Int {
                value: lit.value,
                negative: lit.negative,
            },
        ))
    }

    fn settle_lit(&self, lit: Lit) -> R<TExpr> {
        let ty = match (lit.negative, magnitude(lit.value)) {
            (false, ty) => ty,
            (true, Ty::Scalar(Scalar::UInt(bits))) => Ty::int(bits),
            (true, ty) => ty,
        };
        self.finalize(lit, &ty)
    }

    fn settle(&self, v: Value) -> R<TExpr> {
        match v {
            Value::Typed(t) => Ok(t),
            Value::Lit(l) => self.settle_lit(l),
        }
    }

    fn coerce(&self, t: TExpr, target: &Ty) -> R<TExpr> {
        if t.ty == *target {
            return Ok(t);
        }
        if self.int(&t.ty).is_some() && self.int(target).is_some() {
            if !self.implicit(&t.ty, target) {
                return Err(self.error(
                    "Y01",
                    t.id,
                    format!("expected `{target}`, found `{}`; narrowing needs an explicit `as {target}`", t.ty),
                ));
            }
            return Ok(Self::node(
                ExprId::derived_from(t.id),
                target.clone(),
                TExprKind::Convert(Conversion::Widen, Box::new(t)),
            ));
        }
        if matches!(t.ty, Ty::TypedAddress(_)) && *target == Ty::Scalar(Scalar::Address) {
            return Ok(Self::node(
                ExprId::derived_from(t.id),
                target.clone(),
                TExprKind::Cast(ExplicitCast::EraseAddressEntity, Box::new(t)),
            ));
        }
        // `bytes32` is the same word as `U256` (Lean models both as `U256`).
        let word = Ty::Scalar(Scalar::BytesN(32));
        if (t.ty == Ty::U256 && *target == word) || (t.ty == word && *target == Ty::U256) {
            let cast = ExplicitCast::resolve(&t.ty, target, self.domain)
                .expect("U256 and bytes32 cast both ways");
            return Ok(Self::node(
                ExprId::derived_from(t.id),
                target.clone(),
                TExprKind::Cast(cast, Box::new(t)),
            ));
        }
        match (t.kind, target) {
            (TExprKind::Tuple(items), Ty::Tuple(ts)) if items.len() == ts.len() => {
                let items = items
                    .into_iter()
                    .zip(ts)
                    .map(|(i, ty)| self.coerce(i, ty))
                    .collect::<R<Vec<_>>>()?;
                Ok(Self::node(t.id, target.clone(), TExprKind::Tuple(items)))
            }
            (TExprKind::Array(items), Ty::Vec(elem)) => {
                let items = items
                    .into_iter()
                    .map(|i| self.coerce(i, elem))
                    .collect::<R<Vec<_>>>()?;
                Ok(Self::node(t.id, target.clone(), TExprKind::Array(items)))
            }
            (TExprKind::Some(inner), Ty::Option(ty)) => {
                let inner = self.coerce(*inner, ty)?;
                Ok(Self::node(
                    t.id,
                    target.clone(),
                    TExprKind::Some(Box::new(inner)),
                ))
            }
            (TExprKind::None, Ty::Option(_)) => self.none(t.id, target),
            _ => Err(self.error("Y01", t.id, format!("expected `{target}`, found `{}`", t.ty))),
        }
    }

    /// `none` carries a default payload on EVM; nominal and tuple payloads have
    /// no default the Solidity backend can spell.
    /// C37: `Address<E> as Address<I>` needs `I` to be an `extern entity` and
    /// the entity `E` to provide each of its routes with the same name,
    /// parameter types, return type and `view`ness (a `pure` route is `view`).
    fn check_interface_conformance(&self, at: ExprId, from: &str, to: &str) -> R<()> {
        let refuse = |why: String| {
            Err(self.error("Y03", at, format!("no cast from `Address<{from}>` to `Address<{to}>`: {why}")))
        };
        let Some(iface) = self.program.extern_entities.iter().find(|x| x.name == to) else {
            return refuse(format!("`{to}` is not an `extern entity`; addresses of different entities never convert"));
        };
        let Some(entity) = self.program.entities.iter().find(|x| x.name == from) else {
            return refuse(format!("`{from}` is not an entity of the program"));
        };
        let program_scope = ScopedTypes::new(self.program, DeclarationScope::Program);
        let entity_scope = ScopedTypes::new(self.program, DeclarationScope::Entity(entity.name.clone()));
        let resolve_all = |scope: &ScopedTypes, ps: &[crate::ast::Param]| -> Option<Vec<Ty>> {
            ps.iter().map(|p| scope.resolve(&p.ty)).collect()
        };
        let mut problems = Vec::new();
        for want in &iface.routes {
            let Some(have) = entity.routes.iter().find(|r| r.name == want.name && !r.is_private) else {
                problems.push(format!("`{from}` has no route `{}`", want.name));
                continue;
            };
            let same_params = resolve_all(&program_scope, &want.params) == resolve_all(&entity_scope, &have.params)
                && want.params.len() == have.params.len();
            let same_return = want.return_type.as_ref().map(|t| program_scope.resolve(t))
                == have.return_type.as_ref().map(|t| entity_scope.resolve(t));
            let same_view = want.is_view == (have.is_view || have.is_pure);
            if !(same_params && same_return && same_view) {
                problems.push(format!("`{from}::{}` does not match the signature `{to}` declares", want.name));
            }
        }
        if problems.is_empty() {
            Ok(())
        } else {
            refuse(problems.join("; "))
        }
    }

    /// `{}` where a record is expected: the record with every field at its
    /// default (zero, `false`, `""`, empty, `none`, the first enum variant).
    fn default_value(&self, origin: ExprId, ty: &Ty) -> R<TExpr> {
        let node = |kind| Ok(Self::node(ExprId::derived_from(origin), ty.clone(), kind));
        let zero = || TExprKind::Int { value: U256::ZERO, negative: false };
        match ty {
            Ty::Scalar(Scalar::Bool) => node(TExprKind::Bool(false)),
            Ty::Scalar(Scalar::String) => node(TExprKind::Str(String::new())),
            Ty::Scalar(Scalar::Bytes) => node(TExprKind::Bytes(Vec::new())),
            Ty::Scalar(_) | Ty::TypedAddress(_) => node(zero()),
            Ty::Vec(_) => node(TExprKind::Array(Vec::new())),
            Ty::Option(_) => node(TExprKind::None),
            Ty::Tuple(ts) => {
                let items = ts.iter().map(|t| self.default_value(origin, t)).collect::<R<Vec<_>>>()?;
                node(TExprKind::Tuple(items))
            }
            Ty::Nominal(id) if id.kind == NominalKind::Record => {
                let fields = self
                    .types
                    .record_fields(id)
                    .ok_or_else(|| self.error("Y02", origin, format!("unknown record `{}`", id.name)))?
                    .into_iter()
                    .map(|(name, t)| Ok((name, self.default_value(origin, &t)?)))
                    .collect::<R<Vec<_>>>()?;
                node(TExprKind::Record { id: id.clone(), fields })
            }
            Ty::Nominal(id) => {
                let first = self
                    .types
                    .enumeration(id)
                    .and_then(|decl| decl.variants.first())
                    .ok_or_else(|| self.error("Y02", origin, format!("enum `{}` has no variants", id.name)))?;
                let args = self
                    .types
                    .variant_fields(id, &first.name)
                    .unwrap_or_default()
                    .iter()
                    .map(|t| self.default_value(origin, t))
                    .collect::<R<Vec<_>>>()?;
                node(TExprKind::Variant { id: id.clone(), variant: first.name.clone(), args })
            }
            Ty::Map(..) => Err(self.error("X01", origin, EMPTY_MAP_VALUE.into())),
        }
    }

    fn none(&self, id: ExprId, target: &Ty) -> R<TExpr> {
        fn has_default(ty: &Ty) -> bool {
            match ty {
                Ty::Scalar(_) | Ty::TypedAddress(_) | Ty::Vec(_) => true,
                Ty::Option(t) => has_default(t),
                Ty::Nominal(_) | Ty::Map(..) | Ty::Tuple(_) => false,
            }
        }
        match target {
            Ty::Option(inner)
                if self.domain == Domain::Evm && self.route.is_none() && !has_default(inner) =>
            {
                Err(
                self.error(
                    "X01",
                    id,
                    format!("`none` of `{target}` has no Solidity lowering in a `pure fn` (no default payload)"),
                ))
            }
            _ => Ok(Self::node(id, target.clone(), TExprKind::None)),
        }
    }

    fn against(&self, v: Value, target: &Ty) -> R<TExpr> {
        match v {
            Value::Typed(t) => self.coerce(t, target),
            Value::Lit(l) => self.finalize(l, target),
        }
    }

    /// The common type of several values that flow into one result, with each
    /// value converted to it. Untyped literals take the typed values' type;
    /// all-literal sets use solc's mobile types.
    fn join(&self, values: Vec<Value>, at: ExprId) -> R<(Vec<TExpr>, Ty)> {
        let mut common: Option<Ty> = None;
        for v in &values {
            let ty = match v {
                Value::Typed(t) => t.ty.clone(),
                Value::Lit(_) => continue,
            };
            common = Some(match common {
                None => ty,
                Some(c) => self.common(&c, &ty).ok_or_else(|| {
                    self.error("Y01", at, format!("branches have different types `{c}` and `{ty}`"))
                })?,
            });
        }
        let common = match common {
            Some(c) => c,
            None => {
                let mut acc: Option<Ty> = None;
                for v in &values {
                    if let Value::Lit(l) = v {
                        let ty = if l.negative {
                            self.settle_lit(*l)?.ty
                        } else {
                            mobile(l.value)
                        };
                        acc = Some(match acc {
                            None => ty,
                            Some(c) => self.common(&c, &ty).unwrap_or(Ty::U256),
                        });
                    }
                }
                acc.ok_or_else(|| self.error("Y05", at, "`match` has no arms".into()))?
            }
        };
        let out = values
            .into_iter()
            .map(|v| self.against(v, &common))
            .collect::<R<Vec<_>>>()?;
        Ok((out, common))
    }

    fn check_against(&mut self, e: &Expr, target: &Ty) -> R<TExpr> {
        if is_address(target) && matches!(&e.kind, ExprKind::StringLiteral(s) if s.is_empty()) {
            return Err(self.error("Y01", e.id, EMPTY_STRING_ADDRESS.into()));
        }
        match (&e.kind, target) {
            (ExprKind::MethodCall(recv, name, args), _)
                if name == "fold" && args.len() == 2 && matches!(args[0].kind, ExprKind::IntLiteral(_)) =>
            {
                return self.fold(e, recv, &args[0], &args[1], Some(target));
            }
            (ExprKind::For(p, it, body), Ty::Vec(elem)) => return self.collect(e, p, it, body, Some(elem)),
            (ExprKind::If(c, t, Some(f)), _) => {
                let c = self.check_against(c, &Ty::BOOL)?;
                let t = self.check_against(t, target)?;
                let f = self.check_against(f, target)?;
                Ok(Self::node(
                    e.id,
                    target.clone(),
                    TExprKind::If(Box::new(c), Box::new(t), Box::new(f)),
                ))
            }
            (ExprKind::Let(p, v, body), _) => {
                if let Ok(body) = self.map_alias_let(p, v, |c| c.check_against(body, target))? {
                    return Ok(body);
                }
                let wild = Pattern::Wildcard;
                let swapped = self.discarded_value(p, v, |n| crate::ir::place::mentions(body, n));
                let (p, v) = match &swapped {
                    Some(x) => (&wild, x),
                    None => (p, &**v),
                };
                let depth = self.scope.len();
                let (binder, value) = self.let_binding(p, v)?;
                let body = self.check_against(body, target);
                self.scope.truncate(depth);
                let value = self.close_let(&binder, value)?;
                let body = body?;
                Ok(Self::node(
                    e.id,
                    target.clone(),
                    TExprKind::Let {
                        binder,
                        value: Box::new(value),
                        body: Box::new(body),
                    },
                ))
            }
            (ExprKind::Some(inner), Ty::Option(ty)) => {
                let inner = self.check_against(inner, ty)?;
                Ok(Self::node(
                    e.id,
                    target.clone(),
                    TExprKind::Some(Box::new(inner)),
                ))
            }
            (ExprKind::None, Ty::Option(_)) => self.none(e.id, target),
            (ExprKind::Tuple(items), Ty::Tuple(ts)) if items.len() == ts.len() => {
                let items = items
                    .iter()
                    .zip(ts)
                    .map(|(i, ty)| self.check_against(i, ty))
                    .collect::<R<Vec<_>>>()?;
                Ok(Self::node(e.id, target.clone(), TExprKind::Tuple(items)))
            }
            (ExprKind::ArrayLit(_), Ty::Vec(elem)) if matches!(**elem, Ty::Tuple(_)) => {
                Err(self.error("X01", e.id, VEC_OF_TUPLES.into()))
            }
            (ExprKind::EmptyCollection, Ty::Vec(_)) => {
                Ok(Self::node(e.id, target.clone(), TExprKind::Array(Vec::new())))
            }
            (ExprKind::EmptyCollection, Ty::Nominal(id)) if id.kind == NominalKind::Record => {
                self.default_value(e.id, target)
            }
            (ExprKind::EmptyCollection, Ty::Map(..)) => Err(self.error("X01", e.id, EMPTY_MAP_VALUE.into())),
            (ExprKind::ArrayLit(items), Ty::Vec(elem)) => {
                let items = items
                    .iter()
                    .map(|i| self.check_against(i, elem))
                    .collect::<R<Vec<_>>>()?;
                Ok(Self::node(e.id, target.clone(), TExprKind::Array(items)))
            }
            (ExprKind::NamespacedCall { namespace, name, args, .. }, Ty::Vec(elem))
                if namespace == "std::crypto" && name == "sha256" && args.len() == 1 && **elem == Ty::uint(8) =>
            {
                let a = self.sha256_arg(&args[0])?;
                let call = TExprKind::Call(Callee::Builtin(BuiltinId::Sha256Bytes), vec![a]);
                Ok(Self::node(e.id, target.clone(), call))
            }
            (ExprKind::NamespacedCall { namespace, .. }, _)
                if namespace == "std::math" && self.int(target).is_some() =>
            {
                self.use_ty = Some(target.clone());
                let v = self.infer(e);
                self.use_ty = None;
                self.against(v?, target)
            }
            _ => {
                let v = self.infer(e)?;
                self.against(v, target)
            }
        }
    }

    fn infer_settled(&mut self, e: &Expr) -> R<TExpr> {
        let v = self.infer(e)?;
        self.settle(v)
    }

    /// Whether `e` is a storage map place: `m`, `^m` or `m[k]..` of map type.
    fn is_map_place_expr(&mut self, e: &Expr) -> bool {
        let mut root = e;
        while let ExprKind::Index(base, _) = &root.kind {
            root = base;
        }
        matches!(root.kind, ExprKind::Ident(_) | ExprKind::TemporalRef(_))
            && matches!(self.infer_settled(root).map(|t| t.ty), Ok(Ty::Map(..)))
            && matches!(self.infer_settled(e).map(|t| t.ty), Ok(Ty::Map(..)))
    }

    /// The value `let _x = (m, e, ..)` still evaluates when `_x` is unread
    /// and an item is a storage map (see [`discarded_map_tuple`]), bound to `_`.
    pub(super) fn discarded_value(&mut self, p: &Pattern, v: &Expr, read: impl Fn(&str) -> bool) -> Option<Expr> {
        let read = matches!(p, Pattern::Ident(n) if read(n));
        let items: Vec<Expr> = crate::ir::place::discarded_map_tuple(p, v, read, |e| self.is_map_place_expr(e))?
            .into_iter()
            .cloned()
            .collect();
        let mut items = items;
        Some(match items.len() {
            0 => Expr { id: v.id, kind: ExprKind::BoolLiteral(true) },
            1 => items.pop().unwrap(),
            _ => Expr { id: v.id, kind: ExprKind::Tuple(items) },
        })
    }

    /// `let x = m[k]` (or `if m.exists(k) { m[k] } else { {} }`) with `m[k]`
    /// a map: `x` names the storage place, as a map transform's alias does,
    /// and `body` reads it through the place.
    pub(super) fn map_alias_let<T>(
        &mut self,
        p: &Pattern,
        v: &Expr,
        body: impl FnOnce(&mut Self) -> R<T>,
    ) -> R<Result<T, ()>> {
        let Pattern::Ident(name) = p else { return Ok(Err(())) };
        let place = crate::ir::place::defaulted_entry(v).unwrap_or(v);
        let mut root = place;
        while let ExprKind::Index(base, _) = &root.kind {
            root = base;
        }
        if !matches!(root.kind, ExprKind::Ident(_) | ExprKind::TemporalRef(_)) {
            return Ok(Err(()));
        }
        if !matches!(self.infer_settled(root).map(|t| t.ty), Ok(Ty::Map(..))) {
            return Ok(Err(()));
        }
        let map = self.infer_settled(place)?;
        if !matches!(map.ty, Ty::Map(..)) {
            return Ok(Err(()));
        }
        self.aliases.push((self.scope.len(), name.clone(), map));
        let out = body(self);
        self.aliases.pop();
        out.map(Ok)
    }

    fn infer(&mut self, e: &Expr) -> R<Value> {
        let typed = |ty: Ty, kind: TExprKind| Ok(Value::Typed(Self::node(e.id, ty, kind)));
        match &e.kind {
            ExprKind::IntLiteral(v) => Ok(Value::Lit(Lit {
                id: e.id,
                value: *v,
                negative: false,
                binding: None,
            })),
            ExprKind::BoolLiteral(b) => typed(Ty::BOOL, TExprKind::Bool(*b)),
            ExprKind::StringLiteral(s) => typed(Ty::STRING, TExprKind::Str(s.clone())),
            ExprKind::BytesLiteral(b) => typed(Ty::Scalar(Scalar::Bytes), TExprKind::Bytes(b.clone())),
            ExprKind::UnaryOp(UnaryOp::Neg, inner) => match self.infer(inner)? {
                Value::Lit(l) => Ok(Value::Lit(Lit {
                    id: e.id,
                    value: l.value,
                    negative: !l.negative && !l.value.is_zero(),
                    binding: None,
                })),
                Value::Typed(t) if matches!(self.int(&t.ty), Some((_, true))) => {
                    typed(t.ty.clone(), TExprKind::Unary(UnaryOp::Neg, Box::new(t)))
                }
                Value::Typed(t) => Err(self.error("Y03", e.id, format!("unary `-` is not defined on `{}`", t.ty))),
            },
            ExprKind::UnaryOp(UnaryOp::Deref, _) => Err(self.error(
                "X01",
                e.id,
                "`*x` has no Solidity lowering outside an iterator closure".into(),
            )),
            ExprKind::UnaryOp(op, inner) => {
                let t = self.check_against(inner, &Ty::BOOL)?;
                typed(Ty::BOOL, TExprKind::Unary(op.clone(), Box::new(t)))
            }
            ExprKind::Ident(name) => {
                if let Some((_, _, map)) = self
                    .aliases
                    .iter()
                    .rev()
                    .find(|(depth, a, _)| a == name && !self.scope[*depth..].iter().any(|s| s.name == *name))
                {
                    return Ok(Value::Typed(map.clone()));
                }
                if let Some(s) = self.lookup(name) {
                    if let Some(lit) = self.pending.get(&s.id) {
                        match self.settled.borrow().get(&s.id) {
                            Some(ty) => return typed(ty.clone(), TExprKind::Local(s.id)),
                            None => {
                                return Ok(Value::Lit(Lit {
                                    id: e.id,
                                    binding: Some(s.id),
                                    ..*lit
                                }))
                            }
                        }
                    }
                    let ty = self.bindings[s.id.0 as usize].ty.clone();
                    return typed(ty, TExprKind::Local(s.id));
                }
                if let Some(ty) = self.member_ty(name) {
                    if self.spec_peers.is_some() {
                        return typed(ty, TExprKind::Observed { instance: None, member: name.clone() });
                    }
                    return typed(
                        ty,
                        TExprKind::State {
                            member: name.clone(),
                            version: StateVersion::Entry,
                        },
                    );
                }
                if let Some((entity, ty)) = self.entity_const(name) {
                    return typed(
                        ty,
                        TExprKind::EntityConst {
                            entity,
                            name: name.clone(),
                        },
                    );
                }
                let (library, ty) = self
                    .library_const(name)
                    .ok_or_else(|| {
                        let why = if self.action_params.iter().any(|p| p == name) {
                            format!("unknown name `{name}`: an action parameter is in scope only in its action's `bound` / `assume`; a `check` runs after every action")
                        } else {
                            format!("unknown name `{name}`")
                        };
                        self.error("Y02", e.id, why)
                    })?;
                typed(
                    ty,
                    TExprKind::Const {
                        library,
                        name: name.clone(),
                    },
                )
            }
            ExprKind::BinOp(l, op, r) => self.binop(e, l, op, r),
            ExprKind::Cast(inner, ty) => {
                let target = self
                    .types
                    .resolve(ty)
                    .ok_or_else(|| self.error("Y02", e.id, format!("unknown cast target `{}`", crate::pretty::fmt_type(ty))))?;
                // A literal cast is a literal of the target type, and one that
                // cannot fit it is refused here rather than panicking at run time.
                if let (ExprKind::IntLiteral(_), Ty::Scalar(Scalar::UInt(_) | Scalar::Int(_) | Scalar::Usize)) =
                    (&inner.kind, &target)
                {
                    let lit = self.check_against(inner, &target)?;
                    return typed(target, lit.kind);
                }
                if let ExprKind::IntLiteral(v) = &inner.kind {
                    if self.domain == Domain::Evm
                        && matches!(target, Ty::Scalar(Scalar::Address) | Ty::TypedAddress(_))
                        && !fits(*v, false, 160, false)
                    {
                        return Err(self.error("Y01", inner.id, "integer literal does not fit an address (160 bits)".into()));
                    }
                }
                let src = self.infer_settled(inner)?;
                if let (Ty::TypedAddress(from), Ty::TypedAddress(to)) = (&src.ty, &target) {
                    if from != to {
                        self.check_interface_conformance(e.id, from, to)?;
                        return typed(target.clone(), TExprKind::Cast(ExplicitCast::RetypeAddress, Box::new(src)));
                    }
                }
                let resolve = |this: &Self, src: &TExpr| {
                    ExplicitCast::resolve(&src.ty, &target, this.domain).ok_or_else(|| {
                        this.error("Y03", e.id, format!("no cast from `{}` to `{target}`", src.ty))
                    })
                };
                let cast = resolve(self, &src)?;
                typed(target, TExprKind::Cast(cast, Box::new(src)))
            }
            ExprKind::If(c, t, Some(f)) => {
                let c = self.check_against(c, &Ty::BOOL)?;
                let values = vec![self.infer(t)?, self.infer(f)?];
                let (mut out, ty) = self.join(values, e.id)?;
                let f = out.pop().unwrap();
                let t = out.pop().unwrap();
                typed(ty, TExprKind::If(Box::new(c), Box::new(t), Box::new(f)))
            }
            ExprKind::Let(p, v, body) => {
                if let Ok(body) = self.map_alias_let(p, v, |c| c.infer_settled(body))? {
                    return Ok(Value::Typed(body));
                }
                let wild = Pattern::Wildcard;
                let swapped = self.discarded_value(p, v, |n| crate::ir::place::mentions(body, n));
                let (p, v) = match &swapped {
                    Some(x) => (&wild, x),
                    None => (p, &**v),
                };
                let depth = self.scope.len();
                let (binder, value) = self.let_binding(p, v)?;
                let body = self.infer_settled(body);
                self.scope.truncate(depth);
                let value = self.close_let(&binder, value)?;
                let body = body?;
                typed(
                    body.ty.clone(),
                    TExprKind::Let {
                        binder,
                        value: Box::new(value),
                        body: Box::new(body),
                    },
                )
            }
            ExprKind::Match(subject, arms) => self.match_expr(e, subject, arms),
            ExprKind::Tuple(items) => {
                let items = items
                    .iter()
                    .map(|i| self.infer_settled(i))
                    .collect::<R<Vec<_>>>()?;
                let ty = Ty::Tuple(items.iter().map(|i| i.ty.clone()).collect());
                typed(ty, TExprKind::Tuple(items))
            }
            ExprKind::ArrayLit(items) if items.is_empty() => Err(self.error(
                "Y01",
                e.id,
                "`array()` without elements needs a typed destination".into(),
            )),
            ExprKind::ArrayLit(items) => {
                let mut values = items.iter().map(|i| self.infer(i)).collect::<R<Vec<_>>>()?;
                // Elements typed only by literals settle as a literal `let` does.
                if values.iter().all(|v| matches!(v, Value::Lit(_))) {
                    values = values
                        .into_iter()
                        .map(|v| self.settle(v).map(Value::Typed))
                        .collect::<R<_>>()?;
                }
                let (items, elem) = self.join(values, e.id)?;
                if matches!(elem, Ty::Tuple(_)) {
                    return Err(self.error("X01", e.id, VEC_OF_TUPLES.into()));
                }
                typed(Ty::Vec(Box::new(elem)), TExprKind::Array(items))
            }
            ExprKind::MacroRef(name, args) if self.route.is_some() => {
                Ok(Value::Typed(self.macro_call(e, name, args)?))
            }
            ExprKind::MethodCall(recv, name, args)
                if self.library_name(recv).is_some_and(|l| self.library_fn(l, name).is_some()) =>
            {
                let lib = self.library_name(recv).unwrap().to_owned();
                self.infer(&Expr {
                    id: e.id,
                    kind: ExprKind::EnumVariantWithData(lib, name.clone(), args.clone()),
                })
            }
            ExprKind::FieldAccess(base, name) if self.library_name(base).is_some() => {
                let lib = self.library_name(base).unwrap().to_owned();
                self.qualified_const(e, &lib, name)
            }
            ExprKind::EnumVariant(lib, name)
                if self.program.libraries.iter().any(|l| l.name == *lib && l.constants.iter().any(|c| c.name == *name)) =>
            {
                self.qualified_const(e, lib, name)
            }
            ExprKind::TemporalRef(name) => {
                let ty = self
                    .member_ty(name)
                    .ok_or_else(|| self.error("Y02", e.id, format!("`^{name}` is not a member")))?;
                typed(
                    ty,
                    TExprKind::State {
                        member: name.clone(),
                        version: StateVersion::Committed,
                    },
                )
            }
            ExprKind::MsgField(f) if self.route.is_some() || self.spec_peers.is_some() || self.context_reads => {
                let ty = context_field_ty("msg", f, self.domain)
                    .ok_or_else(|| self.error("Y02", e.id, format!("unknown context field `msg::{f}`")))?;
                typed(ty, TExprKind::Msg(f.clone()))
            }
            ExprKind::SysField(f) if self.route.is_some() || self.spec_peers.is_some() || self.context_reads => {
                // The alternate spellings `ctx { … }` blocks accept (T20).
                let f = &match f.as_str() {
                    "blockNumber" | "number" => "block_number".to_string(),
                    "chainId" => "chainid".to_string(),
                    _ => f.clone(),
                };
                let ty = context_field_ty("sys", f, self.domain)
                    .ok_or_else(|| self.error("Y02", e.id, format!("unknown context field `sys::{f}`")))?;
                typed(ty, TExprKind::Sys(f.clone()))
            }
            // The keyword form `address_of Entity(args)` is `Entity.address(args)`
            // on EVM, in a route as in a specification (no `with { .. }`
            // registry params; E16 refuses it where no CREATE2 address exists).
            ExprKind::AddressOf { entity_name, args, with_params }
                if with_params.is_empty() && self.program.entities.iter().any(|x| x.name == *entity_name) =>
            {
                let entity = entity_name.clone();
                self.entity_address(e, &entity, args)
            }
            ExprKind::MethodCall(recv, m, args) if m == "address" && self.entity_name(recv).is_some() => {
                let entity = self.entity_name(recv).unwrap();
                self.entity_address(e, entity, args)
            }
            ExprKind::FieldAccess(base, f) if f == "address" && self.entity_name(base).is_some() => {
                let entity = self.entity_name(base).unwrap();
                self.entity_address(e, entity, &[])
            }
            ExprKind::FieldAccess(base, f) if self.entity_name(base).is_some() => {
                let entity = self.entity_name(base).unwrap();
                let decl = self.program.entities.iter().find(|x| x.name == entity).unwrap();
                let c = decl
                    .constants
                    .iter()
                    .find(|c| c.name == *f)
                    .ok_or_else(|| self.error("Y02", e.id, format!("`{entity}` has no constant `{f}`")))?;
                let ty = ScopedTypes::new(self.program, DeclarationScope::Entity(entity.to_owned()))
                    .resolve(&c.ty)
                    .ok_or_else(|| self.error("Y02", e.id, format!("unknown type of `{entity}.{f}`")))?;
                typed(
                    ty,
                    TExprKind::EntityConst {
                        entity: entity.to_owned(),
                        name: f.clone(),
                    },
                )
            }
            ExprKind::FieldAccess(base, field) if self.peer_member(base, field).is_some() => {
                let (peer, ty) = self.peer_member(base, field).unwrap();
                typed(ty, TExprKind::Observed { instance: Some(peer), member: field.clone() })
            }
            ExprKind::FieldAccess(base, field) => {
                let b = self.infer_settled(base)?;
                match &b.ty {
                    Ty::Nominal(id) if id.kind == NominalKind::Record => {
                        let fields = self
                            .types
                            .record_fields(id)
                            .ok_or_else(|| self.error("Y02", e.id, "unknown record type".into()))?;
                        let (_, fty) =
                            fields
                                .into_iter()
                                .find(|(n, _)| n == field)
                                .ok_or_else(|| {
                                    self.error("Y02", e.id, format!("no field `{field}` on `{}`", b.ty))
                                })?;
                        typed(fty, TExprKind::Field(Box::new(b), field.clone()))
                    }
                    Ty::Tuple(ts) => {
                        let i: usize = field
                            .parse()
                            .map_err(|_| self.error("Y02", e.id, format!("tuple field `{field}` is not an index")))?;
                        let ty = ts.get(i).cloned().ok_or_else(|| {
                            self.error("Y02", e.id, format!("tuple index {i} out of range"))
                        })?;
                        typed(ty, TExprKind::TupleField(Box::new(b), i))
                    }
                    // `a.balance`: the native balance of an address, a chain
                    // read (`evm::balance(a)`), in routes only.
                    Ty::Scalar(Scalar::Address) if field == "balance" && (self.route.is_some() || self.context_reads) => {
                        typed(Ty::U256, TExprKind::Call(Callee::Builtin(BuiltinId::Evm(EvmFn::Balance)), vec![b]))
                    }
                    // `xs.length`: the field spelling of `xs.len()`.
                    Ty::Vec(_) | Ty::Scalar(Scalar::String | Scalar::Bytes) if field == "length" => {
                        typed(Ty::Scalar(Scalar::Usize), TExprKind::Call(Callee::Builtin(BuiltinId::Len), vec![b]))
                    }
                    other => Err(self.error("Y02", e.id, format!("no field `{field}` on `{other}`"))),
                }
            }
            ExprKind::Some(inner) => {
                let t = self.infer_settled(inner)?;
                typed(
                    Ty::Option(Box::new(t.ty.clone())),
                    TExprKind::Some(Box::new(t)),
                )
            }
            ExprKind::None => Err(self.error("Y01", e.id, "cannot infer the type of `none` here; annotate the binding".into())),
            ExprKind::RecordConstruct(name, fields) => {
                let ty = self.types.resolve(&Type::Simple(name.clone()));
                let Some(Ty::Nominal(id)) =
                    ty.filter(|t| matches!(t, Ty::Nominal(n) if n.kind == NominalKind::Record))
                else {
                    return Err(self.error("Y02", e.id, format!("`{name}` is not a record")));
                };
                let decl = self
                    .types
                    .record_fields(&id)
                    .ok_or_else(|| self.error("Y02", e.id, "unknown record type".into()))?;
                let mut out = Vec::new();
                for (fname, v) in fields {
                    let (_, fty) = decl.iter().find(|(n, _)| n == fname).ok_or_else(|| {
                        self.error("Y02", v.id, format!("no field `{fname}` on `{name}`"))
                    })?;
                    out.push((fname.clone(), self.check_against(v, fty)?));
                }
                typed(
                    Ty::Nominal(id.clone()),
                    TExprKind::Record { id, fields: out },
                )
            }
            ExprKind::RecordUpdate(base, fields) => {
                // The grammar only admits a name as the base, so reading it per
                // copied field cannot fail or repeat an effect.
                let b = self.infer_settled(base)?;
                let Ty::Nominal(id) = b.ty.clone() else {
                    return Err(self.error("Y03", base.id, format!("`{}` is not a record", b.ty)));
                };
                let decl = self
                    .types
                    .record_fields(&id)
                    .ok_or_else(|| self.error("Y03", base.id, format!("`{}` is not a record", id.name)))?;
                let mut out = Vec::new();
                for (fname, v) in fields {
                    let (_, fty) = decl.iter().find(|(n, _)| n == fname).ok_or_else(|| {
                        self.error("Y02", v.id, format!("no field `{fname}` on `{}`", id.name))
                    })?;
                    out.push((fname.clone(), self.check_against(v, fty)?));
                }
                for (fname, fty) in &decl {
                    if !out.iter().any(|(n, _)| n == fname) {
                        let read = Self::node(
                            ExprId::derived_from(b.id),
                            fty.clone(),
                            TExprKind::Field(Box::new(b.clone()), fname.clone()),
                        );
                        out.push((fname.clone(), read));
                    }
                }
                typed(b.ty.clone(), TExprKind::Record { id, fields: out })
            }
            ExprKind::EnumVariant(en, variant) => self.variant(e, en, variant, &[]),
            ExprKind::EnumVariantWithData(ns, name, args) if ns == "evm" => self.evm_call(e, name, args),
            ExprKind::EnumVariantWithData(en, variant, args)
                if self.library_fn(en, variant).is_none() =>
            {
                self.variant(e, en, variant, args)
            }
            ExprKind::FnCall(name, args)
                if name == "address" && args.len() == 1 && self.pure_signature(name).is_none() =>
            {
                self.infer(&Expr {
                    id: e.id,
                    kind: ExprKind::Cast(Box::new(args[0].clone()), Type::Simple("address".into())),
                })
            }
            ExprKind::FnCall(name, args) if name == "hashOf" && self.pure_signature(name).is_none() => {
                let args = args
                    .iter()
                    .map(|a| self.infer_settled(a))
                    .collect::<R<Vec<_>>>()?;
                typed(Ty::U256, TExprKind::Call(Callee::Builtin(BuiltinId::Hash), args))
            }
            ExprKind::FnCall(name, args)
                if name == "addressOf" && self.route.is_some() && self.pure_signature(name).is_none() =>
            {
                let [state] = args.as_slice() else {
                    return Err(self.error("Y04", e.id, "`addressOf` takes one `Entity.state(..)`".into()));
                };
                match &state.kind {
                    ExprKind::MethodCall(recv, m, args) if m == "state" => {
                        let Some(entity) = self.entity_name(recv) else {
                            return Err(self.error("Y02", state.id, "`addressOf` needs an entity's `state(..)`".into()));
                        };
                        self.entity_address(e, entity, args)
                    }
                    _ => Err(self.error("Y02", state.id, "`addressOf` needs an entity's `state(..)`".into())),
                }
            }
            ExprKind::FnCall(name, args) if self.spec_route(None, name).is_some() => {
                let (entity, route) = self.spec_route(None, name).unwrap();
                let args = self.spec_route_args(e, &entity, route, args)?;
                let ret = self.spec_route_result(e, &entity, route)?;
                typed(ret, TExprKind::Call(Callee::Route { instance: None, route: name.clone() }, args))
            }
            ExprKind::MethodCall(base, name, args)
                if matches!(&base.kind, ExprKind::Ident(p) if self.spec_route(Some(p), name).is_some()) =>
            {
                let ExprKind::Ident(peer) = &base.kind else { unreachable!() };
                let (entity, route) = self.spec_route(Some(peer), name).unwrap();
                let args = self.spec_route_args(e, &entity, route, args)?;
                let ret = self.spec_route_result(e, &entity, route)?;
                typed(ret, TExprKind::Call(Callee::Route { instance: Some(peer.clone()), route: name.clone() }, args))
            }
            ExprKind::TraceField(field) if self.spec_peers.is_some() && field == "length" => {
                typed(Ty::U256, TExprKind::Call(Callee::Trace(super::TraceRead::Length), vec![]))
            }
            ExprKind::TraceCall { name, route } if self.spec_peers.is_some() && (name == "count" || name == "lastWas") => {
                let (ty, read) = match name.as_str() {
                    "count" => (Ty::U256, super::TraceRead::Count(route.clone())),
                    _ => (Ty::BOOL, super::TraceRead::LastWas(route.clone())),
                };
                typed(ty, TExprKind::Call(Callee::Trace(read), vec![]))
            }
            ExprKind::FnCall(name, args) if self.spec_queries.contains_key(name) => {
                let (params, result) = self.spec_queries[name].clone();
                if params.len() != args.len() {
                    return Err(self.error("Y04", e.id, format!("`{name}` takes {} arguments", params.len())));
                }
                let args = args
                    .iter()
                    .zip(&params)
                    .map(|(a, p)| self.check_against(a, p))
                    .collect::<R<Vec<_>>>()?;
                typed(result, TExprKind::Call(Callee::Query(name.clone()), args))
            }
            ExprKind::FnCall(name, args) | ExprKind::EnumVariantWithData(_, name, args) => {
                let signature = match &e.kind {
                    ExprKind::EnumVariantWithData(lib, ..) => self
                        .library_fn(lib, name)
                        .and_then(|(l, pf)| self.signature(l, pf)),
                    _ => self.pure_signature(name),
                };
                let (fref, params, result) = signature
                    .ok_or_else(|| self.error("Y02", e.id, format!("unknown function `{name}`")))?;
                if params.len() != args.len() {
                    return Err(
                        self.error("Y04", e.id, format!("`{name}` takes {} arguments", params.len()))
                    );
                }
                let args = args
                    .iter()
                    .zip(&params)
                    .map(|(a, p)| self.check_against(a, p))
                    .collect::<R<Vec<_>>>()?;
                if let Some(a) = args.iter().find(|a| matches!(a.ty, Ty::Map(..)) && !map_place(a)) {
                    return Err(self.error("X01", a.id, MAP_RESULT_COMPANIONS.into()));
                }
                typed(result, TExprKind::Call(Callee::Pure(fref), args))
            }
            ExprKind::NamespacedCall {
                namespace,
                name,
                args,
                ..
            } => {
                let id = BuiltinId::namespaced(namespace, name, args.len()).ok_or_else(|| {
                    self.error("Y02", e.id, format!("unknown function `{namespace}::{name}`"))
                })?;
                if id == BuiltinId::Sha256Bytes {
                    let a = self.sha256_arg(&args[0])?;
                    return typed(Ty::Scalar(Scalar::Bytes), TExprKind::Call(Callee::Builtin(id), vec![a]));
                }
                self.builtin_call(e, id, None, args)
            }
            ExprKind::Index(map, key) => {
                let m = self.infer_settled(map)?;
                if let Ty::Vec(t) = m.ty.clone() {
                    let i = self.infer_settled(key)?;
                    if !matches!(i.ty.integer(self.domain), Some((_, false))) {
                        return Err(self.error("Y03", key.id, format!("cannot index a `Vec` with `{}`", i.ty)));
                    }
                    return typed(*t, TExprKind::VecIndex(Box::new(m), Box::new(i)));
                }
                // `b[i]`: the byte at `i` as a `u8`; out of range reverts as a `Vec` index.
                if m.ty == Ty::Scalar(Scalar::Bytes) {
                    let i = self.infer_settled(key)?;
                    if !matches!(i.ty.integer(self.domain), Some((_, false))) {
                        return Err(self.error("Y03", key.id, format!("cannot index `bytes` with `{}`", i.ty)));
                    }
                    return typed(Ty::Scalar(Scalar::UInt(8)), TExprKind::VecIndex(Box::new(m), Box::new(i)));
                }
                let Ty::Map(k, v) = m.ty.clone() else {
                    return Err(self.error("Y03", e.id, format!("cannot index `{}`", m.ty)));
                };
                let key = self.check_against(key, &k)?;
                typed(*v, TExprKind::MapRead(Box::new(m), Box::new(key)))
            }
            ExprKind::MethodCall(recv, name, args)
                if matches!(name.as_str(), "exists" | "contains") && args.len() == 1 =>
            {
                let m = self.infer_settled(recv)?;
                let Ty::Map(k, _) = m.ty.clone() else {
                    return Err(self.error("Y02", e.id, format!("no method `{name}` on `{}`", m.ty)));
                };
                if !map_place(&m) {
                    return Err(self.error("X01", recv.id, MAP_RESULT_COMPANIONS.into()));
                }
                let key = self.check_against(&args[0], &k)?;
                typed(Ty::BOOL, TExprKind::MapContains(Box::new(m), Box::new(key)))
            }
            ExprKind::MethodCall(recv, name, args) if name == "fold" && args.len() == 2 => {
                Ok(Value::Typed(self.fold(e, recv, &args[0], &args[1], None)?))
            }
            ExprKind::MethodCall(recv, name, args)
                if args.is_empty()
                    && (name == "keys"
                        || name == "collect"
                            && matches!(&recv.kind, ExprKind::MethodCall(_, n, a) if n == "keys" && a.is_empty())) =>
            {
                let m = match &recv.kind {
                    ExprKind::MethodCall(m, _, _) if name == "collect" => m,
                    _ => recv,
                };
                let m = self.infer_settled(m)?;
                let Ty::Map(k, _) = m.ty.clone() else {
                    return Err(self.error("Y02", e.id, format!("no method `keys` on `{}`", m.ty)));
                };
                typed(Ty::Vec(k), TExprKind::MapKeys(Box::new(m)))
            }
            ExprKind::MethodCall(recv, name, args) if name == "is_empty" && args.is_empty() => {
                let r = self.infer_settled(recv)?;
                if !matches!(r.ty, Ty::Map(..) | Ty::Vec(_) | Ty::Scalar(Scalar::String | Scalar::Bytes)) {
                    return Err(self.error("Y02", e.id, format!("no method `is_empty` on `{}`", r.ty)));
                }
                let usize = Ty::Scalar(Scalar::Usize);
                let len = Self::node(
                    ExprId::derived_from(e.id),
                    usize.clone(),
                    TExprKind::Call(Callee::Builtin(BuiltinId::Len), vec![r]),
                );
                let zero = Self::node(ExprId::derived_from(len.id), usize, TExprKind::Int { value: U256::ZERO, negative: false });
                typed(Ty::BOOL, TExprKind::Binary(BinOp::Eq, Box::new(len), Box::new(zero)))
            }
            ExprKind::MethodCall(recv, name, args)
                if name == "collect" && args.is_empty() && matches!(&recv.kind, ExprKind::MethodCall(_, n, _) if n == "split") =>
            {
                self.infer(recv)
            }
            ExprKind::MethodCall(recv, name, args) if name == "collect" && args.is_empty() => {
                Ok(Value::Typed(self.collect_chain(e, recv)?))
            }
            ExprKind::For(p, it, body) => Ok(Value::Typed(self.collect(e, p, it, body, None)?)),
            ExprKind::MethodCall(recv, name, args) => {
                let r = self.infer_settled(recv)?;
                let id = BuiltinId::method(&r.ty, name, args.len()).ok_or_else(|| {
                    let hint = if matches!(r.ty, Ty::Vec(_)) && matches!(name.as_str(), "map" | "filter" | "take") {
                        format!("; iterator adapters chain from `.iter()` (`xs.iter().{name}(..).collect()`), or use `for`")
                    } else {
                        String::new()
                    };
                    self.error("Y02", e.id, format!("no method `{name}` on `{}`{hint}", r.ty))
                })?;
                self.builtin_call(e, id, Some(r), args)
            }
            _ => Err(self.error("X01", e.id, "this expression form has no lowering on this target".into())),
        }
    }

    fn entity_const(&self, name: &str) -> Option<(String, Ty)> {
        if let Some(entity) = self.route.as_ref().map(|r| r.entity) {
            let c = entity.constants.iter().find(|c| c.name == name)?;
            return Some((entity.name.clone(), self.types.resolve(&c.ty)?));
        }
        // A specification without one subject (a multi-instance invariant):
        // the constant of the one instance entity that declares it.
        let mut owners = self.spec_peers.as_ref()?.values().filter_map(|en| {
            let entity = self.program.entities.iter().find(|e| e.name == *en)?;
            let c = entity.constants.iter().find(|c| c.name == name)?;
            let ty = ScopedTypes::new(self.program, DeclarationScope::Entity(entity.name.clone())).resolve(&c.ty)?;
            Some((entity.name.clone(), ty))
        });
        let first = owners.next()?;
        owners.all(|o| o.0 == first.0).then_some(first)
    }

    /// In a specification, the route `name` of the subject (`peer: None`) or of
    /// a peer, when the name is not a `pure fn` or a query.
    fn spec_route(&self, peer: Option<&str>, name: &str) -> Option<(String, &'a crate::ast::Route)> {
        let peers = self.spec_peers.as_ref()?;
        if peer.is_none() && (self.spec_queries.contains_key(name) || self.pure_signature(name).is_some()) {
            return None;
        }
        let entity_name = match peer {
            Some(p) => peers.get(p)?.clone(),
            None => self.route.as_ref()?.entity.name.clone(),
        };
        let entity = self.program.entities.iter().find(|e| e.name == entity_name)?;
        let route = entity.routes.iter().find(|r| r.name == name && !crate::ast::is_init_route(r))?;
        Some((entity_name, route))
    }

    fn spec_route_args(&mut self, e: &Expr, entity: &str, route: &crate::ast::Route, args: &[Expr]) -> R<Vec<TExpr>> {
        if route.params.len() != args.len() {
            return Err(self.error("Y04", e.id, format!("`{entity}::{}` takes {} arguments", route.name, route.params.len())));
        }
        let scope = ScopedTypes::new(self.program, DeclarationScope::Entity(entity.to_owned()));
        args.iter()
            .zip(&route.params)
            .map(|(a, p)| {
                let ty = scope
                    .resolve(&p.ty)
                    .ok_or_else(|| self.error("Y02", a.id, format!("unknown type of parameter `{}`", p.name)))?;
                self.check_against(a, &ty)
            })
            .collect()
    }

    fn spec_route_result(&self, e: &Expr, entity: &str, route: &crate::ast::Route) -> R<Ty> {
        let ty = route
            .return_type
            .as_ref()
            .ok_or_else(|| self.error("Y02", e.id, format!("`{entity}::{}` returns no value", route.name)))?;
        ScopedTypes::new(self.program, DeclarationScope::Entity(entity.to_owned()))
            .resolve(ty)
            .ok_or_else(|| self.error("Y02", e.id, "unknown result type".into()))
    }

    /// `peer.member` in a specification: the peer's name and the member's type.
    fn peer_member(&self, base: &Expr, field: &str) -> Option<(String, Ty)> {
        let ExprKind::Ident(peer) = &base.kind else { return None };
        let entity_name = self.spec_peers.as_ref()?.get(peer)?;
        let entity = self.program.entities.iter().find(|e| e.name == *entity_name)?;
        let member = entity.members.iter().find(|m| m.name == field)?;
        ScopedTypes::new(self.program, DeclarationScope::Entity(entity.name.clone()))
            .resolve(&member.ty)
            .map(|ty| (peer.clone(), ty))
    }

    fn member_ty(&self, name: &str) -> Option<Ty> {
        let route = self.route.as_ref()?;
        route.members.iter().find(|(n, _)| n == name).map(|(_, t)| t.clone())
    }

    /// `Entity` in `Entity.address(..)`, when it names an entity of the program.
    fn entity_name<'e>(&self, e: &'e Expr) -> Option<&'e str> {
        match &e.kind {
            ExprKind::Ident(n)
                if self.route.is_some()
                    && self.lookup(n).is_none()
                    && self.program.entities.iter().any(|x| x.name == *n) =>
            {
                Some(n)
            }
            _ => None,
        }
    }

    /// The identity member types of `entity`, in declaration order.
    fn identity_types(&self, entity: &str) -> Result<Vec<Ty>, String> {
        let decl = self
            .program
            .entities
            .iter()
            .find(|x| x.name == entity)
            .ok_or_else(|| format!("unknown entity `{entity}`"))?;
        let types = ScopedTypes::new(self.program, DeclarationScope::Entity(entity.to_owned()));
        decl.members
            .iter()
            .filter(|m| m.is_identity)
            .map(|m| {
                types
                    .resolve(&m.ty)
                    .ok_or_else(|| format!("unknown type of identity member `{}`", m.name))
            })
            .collect()
    }

    fn entity_address(&mut self, e: &Expr, entity: &str, args: &[Expr]) -> R<Value> {
        let params = self
            .identity_types(entity)
            .map_err(|m| self.error("Y02", e.id, m))?;
        if params.len() != args.len() {
            return Err(self.error(
                "Y04",
                e.id,
                format!("`{entity}.address` takes {} identity arguments", params.len()),
            ));
        }
        let args = args
            .iter()
            .zip(&params)
            .map(|(a, p)| self.check_against(a, p))
            .collect::<R<Vec<_>>>()?;
        Ok(Value::Typed(Self::node(
            e.id,
            Ty::TypedAddress(entity.to_owned()),
            TExprKind::EntityAddress {
                entity: entity.to_owned(),
                args,
            },
        )))
    }

    /// `L` naming a library, not a binding or a member.
    fn library_name<'e>(&self, e: &'e Expr) -> Option<&'e str> {
        match &e.kind {
            ExprKind::Ident(n)
                if self.lookup(n).is_none()
                    && self.member_ty(n).is_none()
                    && self.program.libraries.iter().any(|l| l.name == *n) =>
            {
                Some(n)
            }
            _ => None,
        }
    }

    /// `L.K` / `L::K`: a constant of library `L`.
    fn qualified_const(&self, e: &Expr, lib: &str, name: &str) -> R<Value> {
        let c = self
            .program
            .libraries
            .iter()
            .find(|l| l.name == lib)
            .and_then(|l| l.constants.iter().find(|c| c.name == name))
            .ok_or_else(|| self.error("Y02", e.id, format!("library `{lib}` has no constant `{name}`")))?;
        let ty = self
            .types
            .resolve(&c.ty)
            .ok_or_else(|| self.error("Y02", e.id, format!("unknown type of `{lib}::{name}`")))?;
        Ok(Value::Typed(Self::node(
            e.id,
            ty,
            TExprKind::Const {
                library: lib.to_owned(),
                name: name.to_owned(),
            },
        )))
    }

    fn library_const(&self, name: &str) -> Option<(String, Ty)> {
        let lib = self.library?;
        let decl = self.program.libraries.iter().find(|l| l.name == lib)?;
        let c = decl.constants.iter().find(|c| c.name == name)?;
        Some((lib.to_owned(), self.types.resolve(&c.ty)?))
    }

    fn pure_signature(&self, name: &str) -> Option<(PureFnRef, Vec<Ty>, Ty)> {
        let in_library = self.library.and_then(|lib| self.library_fn(lib, name));
        let (library, pf) = in_library.or_else(|| {
            self.program
                .pure_fns
                .iter()
                .find(|f| f.name == name)
                .map(|f| (None, f))
        })?;
        self.signature(library, pf)
    }

    fn library_fn(&self, lib: &str, name: &str) -> Option<(Option<String>, &'a PureFn)> {
        let l = self.program.libraries.iter().find(|l| l.name == lib)?;
        l.pure_fns
            .iter()
            .find(|f| f.name == name)
            .map(|f| (Some(lib.to_owned()), f))
    }

    fn signature(&self, library: Option<String>, pf: &PureFn) -> Option<(PureFnRef, Vec<Ty>, Ty)> {
        let name = &pf.name;
        let view = ScopedTypes::new(
            self.program,
            library
                .clone()
                .map_or(DeclarationScope::Program, DeclarationScope::Library),
        );
        let params = pf
            .params
            .iter()
            .map(|p| view.resolve(&p.ty))
            .collect::<Option<Vec<_>>>()?;
        let result = view.resolve(&pf.return_type)?;
        Some((
            PureFnRef {
                library,
                name: name.to_owned(),
            },
            params,
            result,
        ))
    }

    fn variant(&mut self, e: &Expr, en: &str, variant: &str, args: &[Expr]) -> R<Value> {
        let Some(Ty::Nominal(id)) = self.types.resolve(&Type::Simple(en.to_owned())) else {
            return Err(self.error("Y02", e.id, format!("`{en}` is not an enum")));
        };
        let fields = self
            .types
            .variant_fields(&id, variant)
            .ok_or_else(|| self.error("Y02", e.id, format!("no variant `{en}::{variant}`")))?;
        if fields.len() != args.len() {
            return Err(self.error(
                "Y04",
                e.id,
                format!("`{en}::{variant}` takes {} values", fields.len()),
            ));
        }
        let args = args
            .iter()
            .zip(&fields)
            .map(|(a, t)| self.check_against(a, t))
            .collect::<R<Vec<_>>>()?;
        Ok(Value::Typed(Self::node(
            e.id,
            Ty::Nominal(id.clone()),
            TExprKind::Variant {
                id,
                variant: variant.to_owned(),
                args,
            },
        )))
    }

    fn builtin_call(
        &mut self,
        e: &Expr,
        id: BuiltinId,
        receiver: Option<TExpr>,
        args: &[Expr],
    ) -> R<Value> {
        let use_ty = self.use_ty.take();
        if id == BuiltinId::Format {
            let ExprKind::StringLiteral(template) = &args[0].kind else {
                return Err(self.error("Y01", args[0].id, "`format` needs a string literal as its format".into()));
            };
            let Some(pieces) = super::format_pieces(template) else {
                return Err(self.error(
                    "Y01",
                    args[0].id,
                    format!(
                        "a `format` template takes `{{}}`, `{{:w}}` or `{{:0w}}` placeholders (w ≤ {}) and `{{{{` / `}}}}` for braces",
                        super::FORMAT_MAX_WIDTH
                    ),
                ));
            };
            let holes = pieces.iter().filter(|p| matches!(p, super::FormatPiece::Hole { .. })).count();
            if holes != args.len() - 1 {
                return Err(self.error(
                    "Y04",
                    e.id,
                    format!("the `format` template has {holes} placeholder(s) for {} value(s)", args.len() - 1),
                ));
            }
            let mut typed_args = vec![self.infer_settled(&args[0])?];
            for a in &args[1..] {
                let value = self.infer_settled(a)?;
                let value = match self.int(&value.ty) {
                    // The helpers take a 256-bit word.
                    Some((_, signed)) => self.coerce(value, &if signed { Ty::int(256) } else { Ty::U256 })?,
                    None if value.ty == Ty::STRING => value,
                    None => {
                        return Err(self.error(
                            "Y01",
                            a.id,
                            format!("`format` takes integers and strings, found `{}`", value.ty),
                        ))
                    }
                };
                typed_args.push(value);
            }
            return Ok(Value::Typed(Self::node(
                e.id,
                Ty::STRING,
                TExprKind::Call(Callee::Builtin(id), typed_args),
            )));
        }
        let mut values = Vec::new();
        for a in args {
            values.push(self.infer(a)?);
        }
        // `abs` / `sign` are overloaded on the sign: a negative literal picks the
        // signed one, and so does a literal `abs` used as a signed type.
        let signed_use = use_ty.as_ref().and_then(|t| self.int(t)).is_some_and(|(_, signed)| signed);
        let signed_abs = id == BuiltinId::Math(MathFn::Abs) && signed_use;
        let shapes: Vec<ArgShape> = values
            .iter()
            .map(|v| match v {
                Value::Lit(l) if l.negative || signed_abs => ArgShape::Signed,
                Value::Lit(_) => ArgShape::Literal,
                Value::Typed(t) => ArgShape::of(&t.ty, self.domain),
            })
            .collect();
        let sig = signature(id, self.domain, &shapes).ok_or_else(|| {
            self.error(
                "X01",
                e.id,
                format!("`{}` has no Solidity lowering for these arguments in a `pure fn`", callee_name(e)),
            )
        })?;
        let carrier = self.math_carrier(id, &values, use_ty.as_ref());
        let bounded = self.bounded_carrier(id, &values, use_ty.as_ref());
        let mut out: Vec<TExpr> = receiver.into_iter().collect();
        for (v, p) in values.into_iter().zip(&sig.params) {
            let t = self.against(v, p)?;
            if let TExprKind::Convert(Conversion::Truncate, inner) = &t.kind {
                let found = &inner.ty;
                let sign_change = matches!(
                    (self.int(found), self.int(p)),
                    (Some((_, a)), Some((_, b))) if a != b
                );
                return Err(if sign_change {
                    self.error(
                        "X01",
                        inner.id,
                        format!(
                            "`{}` takes `{p}` on the Solidity backend, found `{found}`",
                            callee_name(e)
                        ),
                    )
                } else {
                    self.error(
                        "Y01",
                        inner.id,
                        format!("expected `{p}`, found `{found}`; narrowing needs an explicit `as {p}`"),
                    )
                });
            }
            out.push(t);
        }
        let call = Self::node(e.id, sig.result, TExprKind::Call(Callee::Builtin(id), out));
        Ok(Value::Typed(match (carrier, bounded) {
            (Some(t), _) => self.check_into(id, call, &t),
            (None, Some(t)) => Self::node(
                ExprId::derived_from(call.id),
                t,
                TExprKind::Convert(Conversion::Truncate, Box::new(call)),
            ),
            (None, None) => call,
        }))
    }

    /// The operand type `T` a bounded `std::math` result always fits (C17:
    /// `std::math` results in `T`): `min` / `max` / `clamp` return one of their
    /// operands, `divc` / `divr` / `modpow2` at most the first, `sign` of a
    /// signed `T` is -1, 0 or 1. A literal operand must fit `T` as well.
    fn bounded_carrier(&self, id: BuiltinId, values: &[Value], use_ty: Option<&Ty>) -> Option<Ty> {
        let BuiltinId::Math(f) = id else { return None };
        let generic = match f {
            MathFn::Min | MathFn::Max | MathFn::Clamp => values,
            MathFn::DivC | MathFn::DivR | MathFn::ModPow2 | MathFn::Sign => values.get(..1)?,
            _ => return None,
        };
        let mut carrier: Option<Ty> = None;
        for v in generic {
            let Value::Typed(t) = v else { continue };
            carrier = Some(match carrier {
                None => t.ty.clone(),
                Some(c) => self.common(&c, &t.ty)?,
            });
        }
        let all_lits = generic.iter().all(|v| matches!(v, Value::Lit(_)));
        let t = carrier.or_else(|| use_ty.filter(|_| all_lits).cloned())?;
        let (bits, signed) = self.int(&t)?;
        let lits_fit = generic.iter().all(|v| match v {
            Value::Lit(l) => fits(l.value, l.negative, bits, signed),
            Value::Typed(_) => true,
        });
        (bits < 256 && lits_fit && (f != MathFn::Sign || signed)).then_some(t)
    }

    /// The operand type `T` of a `std::math` result that is taken back to `T`
    /// (`STDLIB.md`: one carrier `T`): results the 256-bit helper can return
    /// outside `T`, and pairs, which are two `T` components. The other
    /// helpers return values bounded by their operands.
    fn math_carrier(&self, id: BuiltinId, values: &[Value], use_ty: Option<&Ty>) -> Option<Ty> {
        let generic = match id {
            BuiltinId::Math(
                MathFn::MulDiv | MathFn::MulDivMod | MathFn::DivMod | MathFn::MinMax,
            ) => values,
            BuiltinId::Math(MathFn::Pow | MathFn::Abs) => values.get(..1)?,
            _ => return None,
        };
        let mut carrier: Option<Ty> = None;
        for v in generic {
            let Value::Typed(t) = v else { continue };
            carrier = Some(match carrier {
                None => t.ty.clone(),
                Some(c) => self.common(&c, &t.ty)?,
            });
        }
        let all_lits = generic.iter().all(|v| matches!(v, Value::Lit(_)));
        let t = carrier.or_else(|| use_ty.filter(|_| all_lits).cloned())?;
        let (bits, signed) = self.int(&t)?;
        let unsigned_abs = id == BuiltinId::Math(MathFn::Abs) && !signed;
        (bits < 256 && !unsigned_abs).then_some(t)
    }

    /// `call` (a 256-bit word, or a pair of them) converted to `t`. Only the
    /// `muldivmod` quotient needs a check: a remainder is below the divisor and
    /// `divmod` / `minmax` components are bounded by the operands.
    fn check_into(&mut self, id: BuiltinId, call: TExpr, t: &Ty) -> TExpr {
        let word = match &call.ty {
            Ty::Tuple(ts) => ts[0].clone(),
            ty => ty.clone(),
        };
        let convert = |c: Conversion, x: TExpr| {
            Self::node(
                ExprId::derived_from(x.id),
                t.clone(),
                TExprKind::Convert(c, Box::new(x)),
            )
        };
        let Ty::Tuple(_) = &call.ty else {
            return convert(Conversion::Check, call);
        };
        let first = if id == BuiltinId::Math(MathFn::MulDivMod) {
            Conversion::Check
        } else {
            Conversion::Truncate
        };
        let local = |id: BindingId, at: ExprId| Self::node(at, word.clone(), TExprKind::Local(id));
        let depth = self.scope.len();
        let (qn, rn) = if id == BuiltinId::Math(MathFn::MinMax) {
            ("lo", "hi")
        } else {
            ("q", "r")
        };
        let q = self.bind(qn, word.clone());
        let r = self.bind(rn, word.clone());
        self.scope.truncate(depth);
        let at = call.id;
        let body = Self::node(
            ExprId::derived_from(at),
            Ty::Tuple(vec![t.clone(), t.clone()]),
            TExprKind::Tuple(vec![
                convert(first, local(q, ExprId::derived_from(at))),
                convert(Conversion::Truncate, local(r, ExprId::derived_from(at))),
            ]),
        );
        Self::node(
            ExprId::derived_from(at),
            body.ty.clone(),
            TExprKind::Let {
                binder: Binder::Tuple(vec![Binder::Bind(q), Binder::Bind(r)]),
                value: Box::new(call),
                body: Box::new(body),
            },
        )
    }

    fn binop(&mut self, e: &Expr, l: &Expr, op: &BinOp, r: &Expr) -> R<Value> {
        let node = |ty: Ty, a: TExpr, b: TExpr| {
            Self::node(
                e.id,
                ty,
                TExprKind::Binary(op.clone(), Box::new(a), Box::new(b)),
            )
        };
        if matches!(op, BinOp::And | BinOp::Or) {
            let a = self.check_against(l, &Ty::BOOL)?;
            let b = self.check_against(r, &Ty::BOOL)?;
            return Ok(Value::Typed(node(Ty::BOOL, a, b)));
        }
        if matches!(op, BinOp::Eq | BinOp::Ne) {
            let empty = |x: &Expr| matches!(&x.kind, ExprKind::StringLiteral(s) if s.is_empty());
            for (a, b) in [(l, r), (r, l)] {
                if !empty(b) {
                    continue;
                }
                let t = self.infer_settled(a)?;
                if !is_address(&t.ty) {
                    continue;
                }
                let member = matches!(&a.kind, ExprKind::Ident(n) if self.route.as_ref().is_some_and(|s| {
                    s.members.iter().any(|(m, ty)| m == n && is_address(ty))
                })) || matches!(&a.kind, ExprKind::MsgField(f) if f == "sender")
                    || matches!(&a.kind, ExprKind::SysField(f) if f == "address");
                if self.v20 && member {
                    return Err(self.error("V20", e.id, "reported by V20".into()));
                }
                return Err(self.error(
                    "Y03",
                    e.id,
                    format!(
                        "`{}` is not defined on an address and `\"\"`; {EMPTY_STRING_ADDRESS}",
                        crate::pretty::fmt_binop(op)
                    ),
                ));
            }
            let none = |x: &Expr| matches!(x.kind, ExprKind::None);
            if none(l) != none(r) {
                let (typed_side, none_side) = if none(r) { (l, r) } else { (r, l) };
                let t = self.infer_settled(typed_side)?;
                let n = self.check_against(none_side, &t.ty)?;
                let (a, b) = if none(r) { (t, n) } else { (n, t) };
                return Ok(Value::Typed(node(Ty::BOOL, a, b)));
            }
        }
        let lv = self.infer(l)?;
        let rv = self.infer(r)?;
        if let (Value::Lit(a), Value::Lit(b)) = (&lv, &rv) {
            if !is_cmp(op) {
                let folded = fold(op, *a, *b, e.id).map_err(|m| self.error("E31", e.id, m.into()))?;
                if let Some(folded) = folded {
                    return Ok(Value::Lit(folded));
                }
            }
        }
        if let Some(folded) = self.fold_typed_literals(e, op, &lv, &rv)? {
            return Ok(Value::Typed(folded));
        }
        if matches!(
            op,
            BinOp::WrappingAdd | BinOp::WrappingSub | BinOp::WrappingMul
        ) {
            let typed_int = |v: &Value| match v {
                Value::Typed(t) if self.int(&t.ty).is_some() => Some(t.ty.clone()),
                _ => None,
            };
            let ty = match (typed_int(&lv), typed_int(&rv)) {
                (Some(a), Some(b)) => self.common(&a, &b),
                (Some(t), None) | (None, Some(t)) => Some(t),
                (None, None) => None,
            };
            let Some(ty) = ty else {
                return Err(self.error(
                    "Y03",
                    e.id,
                    format!("`{}` needs an operand of a known integer type", crate::pretty::fmt_binop(op)),
                ));
            };
            let a = self.against(lv, &ty)?;
            let b = self.against(rv, &ty)?;
            return Ok(Value::Typed(node(ty, a, b)));
        }
        let out = self.arith(e, op, lv, rv, node)?;
        if is_cmp(op) {
            return Ok(Value::Typed(out));
        }
        Ok(Value::Typed(out))
    }

    /// On EVM, checked arithmetic on two typed integer literals of one type
    /// (`(255 as u8) + (1 as u8)`) is evaluated here, as the plain literal
    /// form is: a zero divisor is E31 and a result outside the type is Y01.
    /// solc would otherwise fold the printed literals as rationals.
    fn fold_typed_literals(&self, e: &Expr, op: &BinOp, l: &Value, r: &Value) -> R<Option<TExpr>> {
        let (Value::Typed(a), Value::Typed(b)) = (l, r) else {
            return Ok(None);
        };
        let (
            TExprKind::Int { value: x, negative: xn },
            TExprKind::Int { value: y, negative: yn },
        ) = (&a.kind, &b.kind)
        else {
            return Ok(None);
        };
        if self.domain != Domain::Evm || a.ty != b.ty {
            return Ok(None);
        }
        let Some((bits, signed)) = self.int(&a.ty) else {
            return Ok(None);
        };
        if matches!(op, BinOp::Div | BinOp::Mod) && y.is_zero() {
            let what = if *op == BinOp::Div { "division by zero" } else { "remainder by zero" };
            return Err(self.error("E31", e.id, format!("constant {what} on `{}`", a.ty)));
        }
        // Signed operands and the remaining operators keep solc's evaluation.
        if signed || *xn || *yn {
            return Ok(None);
        }
        let (x, y) = (*x, *y);
        let value = match op {
            BinOp::Add | BinOp::Sub | BinOp::Mul => {
                let lit = |value| Lit { id: e.id, value, negative: false, binding: None };
                match fold(op, lit(x), lit(y), e.id) {
                    Ok(Some(r)) if !r.negative => Some(r.value),
                    // Negative or beyond 256 bits: outside every unsigned type.
                    _ => None,
                }
            }
            BinOp::Div => Some(x / y),
            BinOp::Mod => Some(x % y),
            _ => return Ok(None),
        };
        match value {
            Some(v) if fits(v, false, bits, false) => Ok(Some(Self::node(
                e.id,
                a.ty.clone(),
                TExprKind::Int { value: v, negative: false },
            ))),
            _ => Err(self.error(
                "Y01",
                e.id,
                format!(
                    "constant `{}` on `{}` overflows `{}`",
                    crate::pretty::fmt_binop(op),
                    a.ty,
                    a.ty
                ),
            )),
        }
    }

    fn arith(
        &mut self,
        e: &Expr,
        op: &BinOp,
        lv: Value,
        rv: Value,
        node: impl Fn(Ty, TExpr, TExpr) -> TExpr,
    ) -> R<TExpr> {
        if matches!(op, BinOp::Shl | BinOp::Shr) {
            // A literal shifted by a non-literal is evaluated in `uint256` / `int256`.
            let a = match lv {
                Value::Lit(lit) => {
                    self.finalize(lit, &if lit.negative { Ty::int(256) } else { Ty::U256 })?
                }
                Value::Typed(t) => t,
            };
            let b = self.settle(rv)?;
            if !matches!(self.int(&a.ty), Some(_)) || !matches!(self.int(&b.ty), Some((_, false))) {
                return Err(self.error(
                    "Y03",
                    e.id,
                    format!("`{}` is not defined on `{}` and `{}`", crate::pretty::fmt_binop(op), a.ty, b.ty),
                ));
            }
            return Ok(node(a.ty.clone(), a, b));
        }
        let (a, b) = match (lv, rv) {
            (Value::Typed(a), Value::Lit(b)) => {
                let b = self.finalize(b, &a.ty)?;
                (a, b)
            }
            (Value::Lit(a), Value::Typed(b)) => (self.finalize(a, &b.ty)?, b),
            (a, b) => {
                let (a, b) = (self.settle(a)?, self.settle(b)?);
                if self.int(&a.ty).is_some() && self.int(&b.ty).is_some() {
                    let c = self.operator_carrier(op, &a.ty, &b.ty).ok_or_else(|| {
                        self.error(
                            "Y03",
                            e.id,
                            format!(
                                "`{}` on `{}` and `{}`: the operands have no common type; cast one side with `as`",
                                crate::pretty::fmt_binop(op),
                                a.ty,
                                b.ty
                            ),
                        )
                    })?;
                    (self.coerce(a, &c)?, self.coerce(b, &c)?)
                } else if a.ty == b.ty
                    && (matches!(op, BinOp::Eq | BinOp::Ne) || (is_cmp(op) && ordered(&a.ty)))
                {
                    (a, b)
                } else if matches!(op, BinOp::Eq | BinOp::Ne) && is_address(&a.ty) && is_address(&b.ty) {
                    let plain = Ty::Scalar(Scalar::Address);
                    if a.ty != plain && b.ty != plain {
                        return Err(self.error(
                            "Y03",
                            e.id,
                            format!(
                                "`{}` compares `{}` with `{}`, which address different entities; compare plain addresses with `as address`",
                                crate::pretty::fmt_binop(op),
                                a.ty,
                                b.ty
                            ),
                        ));
                    }
                    (self.coerce(a, &plain)?, self.coerce(b, &plain)?)
                } else if is_cmp(op) && is_address(&a.ty) && is_address(&b.ty) {
                    return Err(self.error("Y03", e.id, address_order_message(op)));
                } else {
                    return Err(self.error(
                        "Y03",
                        e.id,
                        format!("`{}` is not defined on `{}` and `{}`", crate::pretty::fmt_binop(op), a.ty, b.ty),
                    ));
                }
            }
        };
        if is_cmp(op) && !matches!(op, BinOp::Eq | BinOp::Ne) && is_address(&a.ty) {
            return Err(self.error("Y03", e.id, address_order_message(op)));
        }
        let ty = if is_cmp(op) { Ty::BOOL } else { a.ty.clone() };
        if !is_cmp(op) && self.int(&ty).is_none() {
            return Err(self.error("Y03", e.id, format!("`{}` is not defined on `{ty}`", crate::pretty::fmt_binop(op))));
        }
        Ok(node(ty, a, b))
    }

    fn let_binding(&mut self, p: &Pattern, v: &Expr) -> R<(Binder, TExpr)> {
        match p {
            Pattern::Ident(name) => {
                let value = self.infer(v)?;
                let pending = match &value {
                    Value::Lit(l) => Some(Lit { binding: None, ..*l }),
                    Value::Typed(_) => None,
                };
                let value = self.settle(value)?;
                if self.route.is_none() && matches!(value.ty, Ty::Map(..)) {
                    return Err(self.error("X01", v.id, "a map is not bound by `let` on EVM; read the map in place".into()));
                }
                let id = self.bind(name, value.ty.clone());
                self.let_bindings.push(id);
                if let Some(lit) = pending {
                    self.pending.insert(id, lit);
                }
                Ok((Binder::Bind(id), value))
            }
            Pattern::Some(_) | Pattern::None | Pattern::Deref(_) => Err(self.error(
                "X01",
                v.id,
                "a `let some(..)` / `let none` / `let *x` pattern has no Solidity lowering in a `pure fn`; use `match`".into(),
            )),
            _ => {
                let value = self.infer_settled(v)?;
                let binder = self.binder(p, &value.ty, v.id)?;
                Ok((binder, value))
            }
        }
    }

    /// A literal-valued `let` takes the type its first typed use gave it, or
    /// keeps its slot when no use decides one.
    fn close_let(&mut self, binder: &Binder, value: TExpr) -> R<TExpr> {
        let Binder::Bind(id) = binder else {
            return Ok(value);
        };
        let Some(lit) = self.pending.remove(id) else {
            return Ok(value);
        };
        let settled = self.settled.borrow_mut().remove(id);
        match settled {
            Some(ty) if ty != value.ty => {
                self.bindings[id.0 as usize].ty = ty.clone();
                self.finalize(lit, &ty)
            }
            _ => Ok(value),
        }
    }

    fn binder(&mut self, p: &Pattern, ty: &Ty, at: ExprId) -> R<Binder> {
        match (p, ty) {
            (Pattern::Ident(n), _) => Ok(Binder::Bind(self.bind(n, ty.clone()))),
            (Pattern::Wildcard, _) => Ok(Binder::Wildcard),
            (Pattern::Tuple(ps), Ty::Tuple(ts)) if ps.len() == ts.len() => Ok(Binder::Tuple(
                ps.iter()
                    .zip(ts)
                    .map(|(p, t)| self.binder(p, t, at))
                    .collect::<R<_>>()?,
            )),
            _ => Err(self.error("Y05", at, format!("pattern cannot match a value of type `{ty}`"))),
        }
    }

    /// `start..end` (typed like `start < end`), a `Vec`, or the keys / values of
    /// a map, with its element type.
    pub(super) fn iterable(&mut self, iter: &Expr) -> R<(Iter, Ty)> {
        match &iter.kind {
            ExprKind::MethodCall(xs, n, args) if n == "iter" && args.is_empty() => self.iterable(xs),
            ExprKind::MethodCall(m, n, args) if (n == "keys" || n == "values") && args.is_empty() => {
                let m = self.infer_settled(m)?;
                let Ty::Map(k, v) = m.ty.clone() else {
                    return Err(self.error("Y03", iter.id, format!("`{n}()` is not defined on `{}`", m.ty)));
                };
                Ok(if n == "keys" { (Iter::Keys(m), *k) } else { (Iter::Values(m), *v) })
            }
            ExprKind::Range(lo, hi) => {
                let (lo, hi) = (self.infer(lo)?, self.infer(hi)?);
                let cmp = self.arith(iter, &BinOp::Lt, lo, hi, |ty, a, b| {
                    Self::node(iter.id, ty, TExprKind::Binary(BinOp::Lt, Box::new(a), Box::new(b)))
                })?;
                let TExprKind::Binary(_, lo, hi) = cmp.kind else {
                    unreachable!("`arith` keeps the comparison")
                };
                let elem = lo.ty.clone();
                Ok((Iter::Range(*lo, *hi), elem))
            }
            _ => {
                let xs = self.infer_settled(iter)?;
                match xs.ty.clone() {
                    Ty::Vec(elem) => Ok((Iter::Vec(xs), *elem)),
                    Ty::Map(k, v) if matches!(iter.kind, ExprKind::Ident(_)) && !matches!(*v, Ty::Map(..)) => {
                        Ok((Iter::Entries(xs), Ty::Tuple(vec![*k, *v])))
                    }
                    Ty::Map(..) => Err(self.error(
                        "X01",
                        iter.id,
                        "only a storage map whose values are not maps is iterated".into(),
                    )),
                    other => Err(self.error("Y03", iter.id, format!("cannot iterate `{other}`"))),
                }
            }
        }
    }

    /// `@name(args)`: the macro body under `let` bindings of its parameters,
    /// which see only the parameters, the members and the constants.
    fn macro_call(&mut self, e: &Expr, name: &str, args: &[Expr]) -> R<TExpr> {
        let entity = self.route.as_ref().unwrap().entity;
        let m = entity
            .macros
            .iter()
            .find(|m| m.name == name)
            .ok_or_else(|| self.error("Y02", e.id, format!("unknown macro `@{name}`")))?;
        if m.params.len() != args.len() {
            return Err(self.error(
                "Y04",
                e.id,
                format!("`@{name}` takes {} arguments, found {}", m.params.len(), args.len()),
            ));
        }
        let resolve = |c: &Self, ty: &crate::ast::Type| {
            c.types
                .resolve(ty)
                .ok_or_else(|| c.error("Y02", e.id, format!("unknown type in macro `@{name}`")))
        };
        let mut params = Vec::new();
        for (p, a) in m.params.iter().zip(args) {
            let ty = resolve(self, &p.ty)?;
            params.push((p.name.as_str(), self.check_against(a, &ty)?));
        }
        let result = resolve(self, &m.return_type)?;
        let outer = std::mem::take(&mut self.scope);
        let ids: Vec<BindingId> = params
            .iter()
            .map(|(n, v)| self.bind(n, v.ty.clone()))
            .collect();
        let body = self.check_against(&m.body, &result);
        self.scope = outer;
        let mut body = body?;
        for (id, (_, value)) in ids.into_iter().zip(params).rev() {
            body = Self::node(
                e.id,
                result.clone(),
                TExprKind::Let {
                    binder: Binder::Bind(id),
                    value: Box::new(value),
                    body: Box::new(body),
                },
            );
        }
        self.macro_roots.insert(body.id, super::MacroRoot { name: name.to_owned(), params: m.params.len() });
        Ok(body)
    }

    /// The closure's parameters and its body with `*x` on a parameter read as `x`.
    fn closure(&self, c: &Expr, arity: usize) -> R<(Vec<Pattern>, Expr)> {
        match &c.kind {
            ExprKind::Closure(ps, body) if ps.len() == arity => {
                let ps: Vec<Pattern> = ps.iter().map(strip_deref).collect();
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
                Ok((ps, body))
            }
            _ => Err(self.error("X01", c.id, format!("expected a closure of {arity} parameters"))),
        }
    }

    /// The source of `recv.<iter|filter|map|take|enumerate>*` and its stages,
    /// outermost last.
    fn chain<'c>(recv: &'c Expr) -> (&'c Expr, Vec<(&'c str, Option<&'c Expr>)>) {
        let mut chain = Vec::new();
        let mut base = recv;
        while let ExprKind::MethodCall(r, n, a) = &base.kind {
            match (n.as_str(), a.as_slice()) {
                ("filter" | "map" | "take", [c]) => chain.push((n.as_str(), Some(c))),
                ("enumerate", []) => chain.push((n.as_str(), None)),
                ("iter", []) => {}
                _ => break,
            }
            base = r;
        }
        chain.reverse();
        (base, chain)
    }

    /// The `take` counts of a chain, in order; they evaluate before the init.
    fn takes(&mut self, chain: &[(&str, Option<&Expr>)]) -> R<Vec<TExpr>> {
        chain
            .iter()
            .filter(|(n, _)| *n == "take")
            .map(|(_, c)| self.check_against(c.expect("a `take` count"), &Ty::Scalar(Scalar::Usize)))
            .collect()
    }

    /// Checks the stages in scope order; returns them and the element type after the last.
    fn stages(
        &mut self,
        chain: Vec<(&str, Option<&Expr>)>,
        mut elem: Ty,
        takes: Vec<TExpr>,
    ) -> R<(Vec<Stage>, Ty)> {
        let mut takes = takes.into_iter();
        let mut stages = Vec::new();
        for (n, c) in chain {
            match (n, c) {
                ("take", _) => stages.push(Stage::Take(takes.next().expect("one count per `take`"))),
                ("enumerate", _) => {
                    elem = Ty::Tuple(vec![Ty::Scalar(Scalar::Usize), elem]);
                    stages.push(Stage::Enumerate);
                }
                (_, Some(c)) => {
                    let (ps, body) = self.closure(c, 1)?;
                    let b = self.binder(&ps[0], &elem, c.id)?;
                    stages.push(if n == "filter" {
                        Stage::Filter(b, self.check_against(&body, &Ty::BOOL)?)
                    } else {
                        let v = self.infer_settled(&body)?;
                        elem = v.ty.clone();
                        Stage::Map(b, v)
                    });
                }
                _ => unreachable!("`filter` / `map` carry a closure"),
            }
        }
        Ok((stages, elem))
    }

    /// `recv.<filter|map|take|enumerate>*.fold(init, f)`. `acc` is the
    /// destination type of a literal `init` (C3). With no destination, an
    /// untyped literal `init` makes the accumulator `U256` (`i256` when
    /// negative): the closure's uses come after the accumulator's type is fixed.
    fn fold(&mut self, e: &Expr, recv: &Expr, init: &Expr, f: &Expr, acc: Option<&Ty>) -> R<TExpr> {
        let (base, chain) = Self::chain(recv);
        let (iter, elem) = self.iterable(base)?;
        let takes = self.takes(&chain)?;
        let init = match acc {
            Some(t) => self.check_against(init, t)?,
            None => match self.infer(init)? {
                Value::Lit(l) => self.finalize(l, &if l.negative { Ty::int(256) } else { Ty::U256 })?,
                Value::Typed(t) => t,
            },
        };
        let depth = self.scope.len();
        let out: R<_> = (|| {
            let (stages, elem) = self.stages(chain, elem, takes)?;
            let acc_ty = init.ty.clone();
            let (ps, body) = self.closure(f, 2)?;
            let acc = self.binder(&ps[0], &acc_ty, f.id)?;
            let item = self.binder(&ps[1], &elem, f.id)?;
            let body = self.check_against(&body, &acc_ty)?;
            Ok((stages, acc, item, body))
        })();
        self.scope.truncate(depth);
        let (stages, acc, item, body) = out?;
        Ok(Self::node(
            e.id,
            init.ty.clone(),
            TExprKind::Fold(Box::new(Fold {
                iter,
                stages,
                init,
                acc,
                item,
                body,
            })),
        ))
    }

    /// `recv.<filter|map|take|enumerate>+.collect()`: a fresh `Vec` of the
    /// elements that pass.
    fn collect_chain(&mut self, e: &Expr, recv: &Expr) -> R<TExpr> {
        let (base, chain) = Self::chain(recv);
        let (iter, elem) = self.iterable(base)?;
        let takes = self.takes(&chain)?;
        let depth = self.scope.len();
        let out: R<_> = (|| {
            let (stages, elem) = self.stages(chain, elem, takes)?;
            if matches!(elem, Ty::Tuple(_)) {
                return Err(self.error("X01", e.id, VEC_OF_TUPLES.into()));
            }
            let id = self.bind("_cam_elem", elem.clone());
            let body = Self::node(ExprId::derived_from(e.id), elem, TExprKind::Local(id));
            Ok((stages, Binder::Bind(id), body))
        })();
        self.scope.truncate(depth);
        let (stages, item, body) = out?;
        Ok(Self::node(
            e.id,
            Ty::Vec(Box::new(body.ty.clone())),
            TExprKind::Collect(Box::new(Collect { iter, stages, item, body })),
        ))
    }

    /// `for p in it { body }` as a value: the `Vec` of `body` per element.
    /// `for p in <chain> { body }`, which is `<chain>.map(|p| body).collect()`.
    fn collect(&mut self, e: &Expr, p: &Pattern, it: &Expr, body: &Expr, elem: Option<&Ty>) -> R<TExpr> {
        let (base, chain) = Self::chain(it);
        let (iter, item_ty) = self.iterable(base)?;
        let takes = self.takes(&chain)?;
        let depth = self.scope.len();
        let out = self.stages(chain, item_ty, takes).and_then(|(stages, item_ty)| {
            let item = self.binder(&strip_deref(p), &item_ty, e.id)?;
            let body = match elem {
                Some(t) => self.check_against(body, t),
                None => self.infer_settled(body),
            }?;
            Ok((stages, item, body))
        });
        self.scope.truncate(depth);
        let (stages, item, body) = out?;
        if matches!(body.ty, Ty::Tuple(_)) {
            return Err(self.error("X01", e.id, VEC_OF_TUPLES.into()));
        }
        Ok(Self::node(
            e.id,
            Ty::Vec(Box::new(body.ty.clone())),
            TExprKind::Collect(Box::new(Collect { iter, stages, item, body })),
        ))
    }

    fn sha256_arg(&mut self, a: &Expr) -> R<TExpr> {
        let t = self.infer_settled(a)?;
        if matches!(t.ty, Ty::Scalar(Scalar::String | Scalar::Bytes)) {
            Ok(t)
        } else {
            Err(self.error("Y01", a.id, format!("expected `String` or `bytes`, found `{}`", t.ty)))
        }
    }

    fn evm_call(&mut self, e: &Expr, name: &str, args: &[Expr]) -> R<Value> {
        let Some(f) = EvmFn::of(name, args.len()) else {
            return Err(self.error("Y02", e.id, format!("no pure `evm::{name}` taking {} arguments", args.len())));
        };
        let word = |this: &mut Self, a: &Expr| -> R<TExpr> {
            let t = this.infer_settled(a)?;
            if t.ty == Ty::U256 || t.ty == Ty::Scalar(Scalar::BytesN(32)) {
                Ok(t)
            } else {
                Err(this.error("Y01", a.id, format!("expected `U256` or `bytes32`, found `{}`", t.ty)))
            }
        };
        let (args, result) = match f {
            EvmFn::Ecrecover => (
                vec![
                    word(self, &args[0])?,
                    self.check_against(&args[1], &Ty::uint(8))?,
                    word(self, &args[2])?,
                    word(self, &args[3])?,
                ],
                Ty::Scalar(Scalar::Address),
            ),
            EvmFn::Balance | EvmFn::CodeSize => (vec![self.check_against(&args[0], &Ty::Scalar(Scalar::Address))?], Ty::U256),
            EvmFn::Blockhash => (vec![self.check_against(&args[0], &Ty::U256)?], Ty::U256),
            EvmFn::EncodeCall => {
                let mut checked = vec![self.check_against(&args[0], &Ty::uint(32))?];
                for a in &args[1..] {
                    let t = self.infer_settled(a)?;
                    if !self.abi_exact(&t.ty, 0) {
                        return Err(self.error(
                            "Y01",
                            a.id,
                            format!("`evm::encodeCall` cannot encode a value of type `{}`", t.ty),
                        ));
                    }
                    checked.push(t);
                }
                (checked, Ty::Scalar(Scalar::Bytes))
            }
            _ => (
                args.iter().map(|a| self.infer_settled(a)).collect::<R<Vec<_>>>()?,
                Ty::U256,
            ),
        };
        Ok(Value::Typed(Self::node(
            e.id,
            result,
            TExprKind::Call(Callee::Builtin(BuiltinId::Evm(f)), args),
        )))
    }

    /// Whether `abi.encode` of `ty` has an exact byte model on every target:
    /// integers, `bool`, addresses, `bytes32`, `String`, `bytes`, and `Vec`s
    /// and records of these.
    fn abi_exact(&self, ty: &Ty, depth: u32) -> bool {
        match ty {
            Ty::Scalar(
                Scalar::UInt(_)
                | Scalar::Int(_)
                | Scalar::Usize
                | Scalar::Bool
                | Scalar::Address
                | Scalar::BytesN(32)
                | Scalar::String
                | Scalar::Bytes,
            )
            | Ty::TypedAddress(_) => true,
            Ty::Vec(t) => depth < 8 && self.abi_exact(t, depth + 1),
            Ty::Nominal(id) if id.kind == NominalKind::Record && depth < 8 => self
                .types
                .record_fields(id)
                .is_some_and(|fs| !fs.is_empty() && fs.iter().all(|(_, t)| self.abi_exact(t, depth + 1))),
            _ => false,
        }
    }

    fn match_expr(&mut self, e: &Expr, subject: &Expr, arms: &[crate::ast::MatchArm]) -> R<Value> {
        let s = self.infer_settled(subject)?;
        let mut patterns = Vec::new();
        let mut values = Vec::new();
        for arm in arms {
            let depth = self.scope.len();
            let pattern = self.arm_pattern(&arm.pattern, &s.ty, subject.id);
            let body = pattern.and_then(|p| Ok((p, self.infer(&arm.body)?)));
            self.scope.truncate(depth);
            let (p, v) = body?;
            patterns.push(p);
            values.push(v);
        }
        let (bodies, ty) = self.join(values, e.id)?;
        let arms = patterns
            .into_iter()
            .zip(bodies)
            .map(|(pattern, body)| Arm { pattern, body })
            .collect();
        Ok(Value::Typed(Self::node(
            e.id,
            ty,
            TExprKind::Match(Box::new(s), arms),
        )))
    }

    fn arm_pattern(&mut self, p: &MatchPattern, subject: &Ty, at: ExprId) -> R<ArmPattern> {
        let enum_id = |this: &Self, en: &str| match (
            this.types.resolve(&Type::Simple(en.to_owned())),
            subject,
        ) {
            (Some(Ty::Nominal(a)), Ty::Nominal(b)) if a == *b && a.kind == NominalKind::Enum => {
                Ok(a)
            }
            _ => Err(this.error("Y05", at, format!("`{en}` pattern cannot match a value of type `{subject}`"))),
        };
        match p {
            MatchPattern::Wildcard => Ok(ArmPattern::Wildcard),
            MatchPattern::Ident(n) => Ok(ArmPattern::Bind(self.bind(n, subject.clone()))),
            MatchPattern::EnumVariant(en, v) | MatchPattern::EnumVariantWithData(en, v, _) => {
                let id = enum_id(self, en)?;
                let fields = self
                    .types
                    .variant_fields(&id, v)
                    .ok_or_else(|| self.error("Y02", at, format!("no variant `{en}::{v}`")))?;
                let pats: &[Pattern] = match p {
                    MatchPattern::EnumVariantWithData(_, _, ps) => ps,
                    _ => &[],
                };
                if pats.len() != fields.len() {
                    return Err(self.error("Y04", at, format!("`{en}::{v}` has {} values", fields.len())));
                }
                let fields = pats
                    .iter()
                    .zip(&fields)
                    .map(|(p, t)| self.binder(p, t, at))
                    .collect::<R<_>>()?;
                Ok(ArmPattern::Variant {
                    name: v.clone(),
                    fields,
                })
            }
            MatchPattern::IntLiteral(n) => match self.int(subject) {
                Some((bits, signed)) if fits(*n, false, bits, signed) => Ok(ArmPattern::Int(*n)),
                _ => Err(self.error("Y05", at, format!("integer pattern cannot match a value of type `{subject}`"))),
            },
            MatchPattern::BoolLiteral(b) if *subject == Ty::BOOL => Ok(ArmPattern::Bool(*b)),
            MatchPattern::Some(inner) => match subject {
                Ty::Option(t) => Ok(ArmPattern::Some(self.binder(inner, t, at)?)),
                _ => Err(self.error("Y05", at, format!("`some` pattern cannot match a value of type `{subject}`"))),
            },
            MatchPattern::None if matches!(subject, Ty::Option(_)) => Ok(ArmPattern::None),
            _ => Err(self.error("Y05", at, format!("pattern cannot match a value of type `{subject}`"))),
        }
    }
}

/// A closure or `for` parameter `*x` binds the element as `x`.
fn strip_deref(p: &Pattern) -> Pattern {
    match p {
        Pattern::Deref(inner) => strip_deref(inner),
        Pattern::Tuple(ps) => Pattern::Tuple(ps.iter().map(strip_deref).collect()),
        p => p.clone(),
    }
}

fn pattern_names(p: &Pattern, out: &mut Vec<String>) {
    match p {
        Pattern::Ident(n) => out.push(n.clone()),
        Pattern::Tuple(ps) => ps.iter().for_each(|p| pattern_names(p, out)),
        Pattern::Deref(p) | Pattern::Some(p) => pattern_names(p, out),
        Pattern::Wildcard | Pattern::None => {}
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn program(src: &str) -> Program {
        let mut p = crate::ProgramParser::new().parse(src).unwrap();
        crate::ast::normalize_program_types(&mut p);
        p
    }

    fn checked(src: &str) -> TypedProgram {
        let t = check_program(&program(src), Domain::Evm);
        assert!(t.errors.is_empty(), "{:?}", t.errors);
        t
    }

    fn let_types(t: &TypedProgram, f: &str) -> Vec<(String, String)> {
        let f = t.pure_fn(None, f).unwrap();
        f.let_bindings
            .iter()
            .map(|b| {
                let b = &f.bindings[b.0 as usize];
                (b.name.clone(), b.ty.to_string())
            })
            .collect()
    }

    fn conversions(e: &TExpr, out: &mut Vec<(Conversion, String, String)>) {
        if let TExprKind::Convert(c, inner) = &e.kind {
            out.push((*c, inner.ty.to_string(), e.ty.to_string()));
        }
        match &e.kind {
            TExprKind::Unary(_, a)
            | TExprKind::Convert(_, a)
            | TExprKind::Cast(_, a)
            | TExprKind::Some(a) => conversions(a, out),
            TExprKind::TupleField(a, _) | TExprKind::Field(a, _) => conversions(a, out),
            TExprKind::Binary(_, a, b) => {
                conversions(a, out);
                conversions(b, out);
            }
            TExprKind::If(a, b, c) => {
                conversions(a, out);
                conversions(b, out);
                conversions(c, out);
            }
            TExprKind::Let { value, body, .. } => {
                conversions(value, out);
                conversions(body, out);
            }
            TExprKind::Match(s, arms) => {
                conversions(s, out);
                arms.iter().for_each(|a| conversions(&a.body, out));
            }
            TExprKind::Tuple(xs) | TExprKind::Call(_, xs) | TExprKind::Variant { args: xs, .. } => {
                xs.iter().for_each(|x| conversions(x, out))
            }
            TExprKind::Record { fields, .. } => {
                fields.iter().for_each(|(_, x)| conversions(x, out))
            }
            _ => {}
        }
    }

    fn convs(t: &TypedProgram, f: &str) -> Vec<(Conversion, String, String)> {
        let mut out = Vec::new();
        conversions(&t.pure_fn(None, f).unwrap().body, &mut out);
        out
    }

    #[test]
    fn typed_lets_keep_their_type_and_literal_lets_take_it_from_use() {
        let t = checked(
            "pure fn f(a: u8, b: U256) -> U256 { let x = a + b; let y = b + a; let z = 7; x + y + z }",
        );
        assert_eq!(
            let_types(&t, "f"),
            vec![
                ("x".into(), "U256".into()),
                ("y".into(), "U256".into()),
                ("z".into(), "U256".into())
            ]
        );
        assert!(convs(&t, "f")
            .iter()
            .all(|(c, _, _)| *c == Conversion::Widen));
        let t = checked(
            "pure fn f(a: u8) -> u8 { let x = 5; a + x }
             pure fn g(a: i16) -> i16 { let m = -7; a * m }
             pure fn h() -> address { let w = 0xa01; w }
             pure fn k() -> U256 { let n = 12; n }",
        );
        assert_eq!(let_types(&t, "f"), vec![("x".into(), "u8".into())]);
        assert_eq!(let_types(&t, "g"), vec![("m".into(), "i16".into())]);
        assert_eq!(let_types(&t, "h"), vec![("w".into(), "address".into())]);
        assert_eq!(let_types(&t, "k"), vec![("n".into(), "U256".into())]);
        let t = check_program(
            &program("pure fn f(a: u8) -> u8 { let x = 300; a + x }"),
            Domain::Evm,
        );
        assert_eq!(t.errors.len(), 1);
        assert_eq!(t.errors[0].code, "Y01");
        assert!(t.errors[0].message.contains("`x` is the literal `300`"), "{}", t.errors[0].message);
    }

    #[test]
    fn address_ordering_and_empty_string_addresses_are_errors() {
        assert_eq!(codes("pure fn f(a: address, b: address) -> bool { a < b }"), ["Y03"]);
        assert_eq!(codes("pure fn f(a: address) -> bool { a >= 0x1 }"), ["Y03"]);
        assert_eq!(codes("pure fn f() -> address { \"\" }"), ["Y01"]);
        assert_eq!(codes("pure fn f(a: address) -> bool { a == \"\" }"), ["Y03"]);
        assert!(codes("pure fn f(a: address, b: address) -> bool { (a as U256) < (b as U256) }").is_empty());
        assert!(codes("pure fn f(a: address, b: address) -> bool { a == b }").is_empty());
    }

    #[test]
    fn literals_take_their_peer_type_and_fold() {
        let t = checked("pure fn f(a: u16) -> u16 { a * 2 + (1 << 4) }");
        assert!(convs(&t, "f").is_empty());
        let TExprKind::Binary(_, _, rhs) = &t.pure_fn(None, "f").unwrap().body.kind else {
            panic!()
        };
        assert_eq!(
            rhs.kind,
            TExprKind::Int {
                value: U256::from(16u8),
                negative: false
            }
        );
    }

    #[test]
    fn literal_shifted_by_a_variable_is_uint256() {
        let t = checked("pure fn f(n: u8) -> U256 { 1 << n }");
        assert_eq!(t.pure_fn(None, "f").unwrap().body.ty, Ty::U256);
    }

    #[test]
    fn math_builtins_are_uint256_on_evm() {
        let t = checked("pure fn f(a: u8, b: u8) -> u8 { std::math::min(a, b) }");
        assert_eq!(
            convs(&t, "f"),
            vec![
                (Conversion::Truncate, "U256".into(), "u8".into()),
                (Conversion::Widen, "u8".into(), "U256".into()),
                (Conversion::Widen, "u8".into(), "U256".into()),
            ]
        );
    }

    #[test]
    fn untyped_literal_fold_accumulator_is_the_word_without_a_destination() {
        let t = checked(
            "pure fn a(n: u8) -> U256 { let s = (0..n).fold(0, |acc, x| acc + x); s }
             pure fn b(n: u8) -> U256 { (0..n).fold(0, |acc, x| acc + x) + 1 }
             pure fn c(n: u8) -> u32 { (0..n).fold(0, |acc, x| acc + x) }",
        );
        assert_eq!(let_types(&t, "a"), vec![("s".into(), "U256".into())]);
        let body = |f: &str| t.pure_fn(None, f).unwrap().body.clone();
        let TExprKind::Let { value, .. } = &body("a").kind else { panic!() };
        assert_eq!(value.ty, Ty::U256);
        assert_eq!(body("b").ty, Ty::U256);
        assert_eq!(body("c").ty, Ty::uint(32));
    }

    #[test]
    fn untyped_let_keeps_its_value_type_and_operators_never_narrow() {
        let t = checked(
            "pure fn f(c: bool) -> u64 { let x = if c { 1 } else { 0 }; x + 255 }
             pure fn g(a: u8, b: u8) -> u64 { (a + b) * 100 }",
        );
        assert_eq!(let_types(&t, "f"), vec![("x".into(), "u8".into())]);
        assert_eq!(convs(&t, "g"), vec![(Conversion::Widen, "u8".into(), "u64".into())]);
    }

    #[test]
    fn hoisted_match_never_truncates_into_its_temporary() {
        let t = checked("pure fn f(s: u8, a: U256) -> U256 { match s { 0 => a + 0, _ => a } }");
        assert!(convs(&t, "f").is_empty(), "{:?}", convs(&t, "f"));
        assert_eq!(t.pure_fn(None, "f").unwrap().body.ty, Ty::U256);
    }

    #[test]
    fn records_options_and_tuples_check_against_their_slots() {
        let t = checked(
            "record P { x: u8, y: U256 }
             pure fn f(a: u8) -> (Option<u16>, P) { let p = P { x: 1, y: a }; (some(a), p) }",
        );
        assert_eq!(
            convs(&t, "f"),
            vec![
                (Conversion::Widen, "u8".into(), "U256".into()),
                (Conversion::Widen, "u8".into(), "u16".into())
            ]
        );
        assert_eq!(let_types(&t, "f"), vec![("p".into(), "P".into())]);
    }

    #[test]
    fn errors_carry_source_spans() {
        let src = "pure fn f(a: bool) -> U256 { a + 1 }";
        let t = check_program(&program(src), Domain::Evm);
        let e = &t.errors[0];
        assert_eq!(e.owner, "f");
        let span = e.span.expect("span");
        assert_eq!(&src[span.start..span.end], "1");
    }

    #[test]
    fn unselected_functions_are_reported_not_checked() {
        let t = check_program(
            &program("pure fn f(xs: Vec<U256>) -> U256 { xs.iter().sum() }"),
            Domain::Evm,
        );
        assert!(t.pure_fns.is_empty() && t.errors.is_empty());
        assert_eq!(
            t.unselected[0].reason,
            super::super::Rejection::Form("method call")
        );
    }

    fn body<'t>(t: &'t TypedProgram, f: &str) -> &'t TExpr {
        &t.pure_fn(None, f).unwrap_or_else(|| panic!("{:?}", t.unselected)).body
    }

    #[test]
    fn operators_keep_their_carrier_under_a_narrow_result() {
        let t = checked(
            "pure fn g(a: u8, b: U256) -> u8 { if a + b > 3 { a } else { 1 } }
             pure fn h(a: u8, b: u8) -> u8 { a + b }
             pure fn k(a: u8, b: U256) -> U256 { a + b }",
        );
        assert_eq!(codes("pure fn f(a: u8, b: U256) -> u8 { a + b }"), vec!["Y01"]);
        assert!(codes("pure fn f(a: u8, b: U256) -> u8 { (a + b) as u8 }").is_empty());
        assert_eq!(convs(&t, "g"), vec![(Conversion::Widen, "u8".into(), "U256".into())]);
        assert!(convs(&t, "h").is_empty());
        assert_eq!(convs(&t, "k"), vec![(Conversion::Widen, "u8".into(), "U256".into())]);
    }

    #[test]
    fn wrapping_operators_take_main_operand_width() {
        let t = checked(
            "pure fn f(a: u8, b: u8) -> U256 { a +% b }
             pure fn g(a: u8, b: U256) -> U256 { a +% b }",
        );
        assert_eq!(
            convs(&t, "f"),
            vec![(Conversion::Widen, "u8".into(), "U256".into())]
        );
        assert_eq!(body(&t, "g").ty, Ty::U256);
    }

    #[test]
    fn parse_is_a_match_subject_and_wide_signed_binds_int256() {
        let t = checked(
            "pure fn f(s: String) -> i128 { match std::str::parse_i128(s, 10) { some(v) => v as i128, none => 0 } }",
        );
        let TExprKind::Match(subject, _) = &body(&t, "f").kind else {
            panic!("{:?}", body(&t, "f"))
        };
        assert_eq!(subject.ty, Ty::Option(Box::new(Ty::int(256))));
        // Outside a `match` subject `parse_*` is typed too; only the Solidity
        // printer needs it as a subject, which its validation refuses (P11b-6f).
        let t = check_program(
            &program("pure fn g(s: String) -> Option<u64> { std::str::parse_u64(s, 10) }"),
            Domain::Evm,
        );
        assert!(t.errors.is_empty(), "{:?}", t.errors);
        assert_eq!(t.pure_fn(None, "g").unwrap().body.ty, Ty::Option(Box::new(Ty::uint(64))));
    }

    #[test]
    fn none_needs_a_default_payload_on_evm() {
        checked("pure fn f(b: bool) -> Option<Option<u64>> { if b { none } else { some(none) } }");
        let t = check_program(
            &program(
                "record P { a: u64 }
                 pure fn g(b: bool) -> Option<P> { if b { none } else { none } }",
            ),
            Domain::Evm,
        );
        assert!(
            t.errors.iter().any(|e| e.message.contains("no default payload")),
            "{:?}",
            t.errors
        );
    }

    #[test]
    fn mixed_sign_operators_use_the_rule_2_carrier() {
        let t = checked(
            "pure fn f(a: i64, b: u32) -> i64 { a + b }
             pure fn g(a: i64, b: u64) -> i128 { a + b }
             pure fn h(a: i8, b: u8) -> i16 { a * b }
             pure fn k(a: i8, b: u128) -> bool { a < b }",
        );
        let operator_ty = |name: &str| {
            let mut e = body(&t, name);
            while let TExprKind::Convert(_, x) = &e.kind {
                e = x;
            }
            let TExprKind::Binary(_, a, b) = &e.kind else {
                panic!("{name}: {:?}", e.kind)
            };
            assert_eq!(a.ty, b.ty, "{name}");
            a.ty.clone()
        };
        assert_eq!(operator_ty("f"), Ty::int(64));
        assert_eq!(operator_ty("g"), Ty::int(128));
        assert_eq!(operator_ty("h"), Ty::int(16));
        assert_eq!(operator_ty("k"), Ty::int(256));
        let t = check_program(
            &program("pure fn m(a: i64, b: u128) -> i64 { a + b }"),
            Domain::Evm,
        );
        assert_eq!(t.errors.len(), 1, "{:?}", t.errors);
    }

    #[test]
    fn std_math_results_return_to_the_carrier() {
        let t = checked(
            "pure fn f(x: u64, y: u64, z: u64) -> u64 { std::math::muldiv(x, y, z) }
             pure fn g(x: i64) -> i64 { std::math::abs(x) }
             pure fn h(x: u64, y: u64) -> u64 { std::math::min(x, y) }
             pure fn k(x: U256, y: U256, z: U256) -> U256 { std::math::muldiv(x, y, z) }
             pure fn m(a: u64, b: u64) -> (u64, u64) { std::math::muldivmod(a, b, a) }
             pure fn n(a: u64, b: u64) -> (u64, u64) { std::math::minmax(a, b) }",
        );
        let check = |name: &str| {
            let TExprKind::Convert(Conversion::Check, x) = &body(&t, name).kind else {
                panic!("{name}: {:?}", body(&t, name).kind)
            };
            assert!(matches!(x.kind, TExprKind::Call(..)), "{name}");
        };
        check("f");
        check("g");
        assert!(!matches!(body(&t, "h").kind, TExprKind::Convert(Conversion::Check, _)));
        assert!(!matches!(body(&t, "k").kind, TExprKind::Convert(Conversion::Check, _)));
        let pair = |name: &str| {
            let TExprKind::Let { body: rest, .. } = &body(&t, name).kind else {
                panic!("{name}: {:?}", body(&t, name).kind)
            };
            let TExprKind::Tuple(parts) = &rest.kind else { panic!("{name}") };
            parts
                .iter()
                .map(|p| match &p.kind {
                    TExprKind::Convert(c, _) => *c,
                    other => panic!("{name}: {other:?}"),
                })
                .collect::<Vec<_>>()
        };
        assert_eq!(pair("m"), vec![Conversion::Check, Conversion::Truncate]);
        assert_eq!(pair("n"), vec![Conversion::Truncate, Conversion::Truncate]);
    }

    #[test]
    fn casts_start_from_the_operand_type() {
        let t = checked(
            "pure fn f(x: i64) -> i64 { std::math::sign(x) as i64 }
             pure fn g(x: i64) -> U256 {
                 let y = x;
                 y as U256
             }",
        );
        let TExprKind::Cast(_, src) = &body(&t, "f").kind else {
            panic!("{:?}", body(&t, "f"))
        };
        assert_eq!(src.ty, Ty::int(64));
        let TExprKind::Let { body: g, .. } = &body(&t, "g").kind else {
            panic!()
        };
        let TExprKind::Cast(_, y) = &g.kind else {
            panic!()
        };
        assert_eq!(y.ty, Ty::int(64));
    }

    fn codes(src: &str) -> Vec<&'static str> {
        check_program(&program(src), Domain::Evm)
            .errors
            .iter()
            .map(|e| e.code)
            .collect()
    }

    #[test]
    fn errors_are_coded_by_kind() {
        assert_eq!(codes("pure fn f(a: bool) -> U256 { a + 1 }"), ["Y01"]);
        assert_eq!(codes("pure fn f(a: u8) -> u8 { b }"), ["Y02"]);
        assert_eq!(codes("pure fn f(a: bool, b: bool) -> bool { a < b }"), ["Y03"]);
        assert_eq!(codes("pure fn g(a: u8) -> u8 { a } pure fn f(a: u8) -> u8 { g(a, a) }"), ["Y04"]);
        assert_eq!(codes("pure fn f(a: bool) -> u8 { match a { 1 => 1, _ => 0 } }"), ["Y05"]);
    }

    #[test]
    fn constant_evaluation_errors_are_e31() {
        let src = "library L {
            const D: U256 = 1 / 0
            const M: U256 = 7 % 0
            const A: U256 = 115792089237316195423570985008687907853269984665640564039457584007913129639935 + 1
            const S: U256 = 1 << 256
            const Z: U256 = 0 << 300
            const H: U256 = 7 / 2
        }";
        let t = check_program(&program(src), Domain::Evm);
        let got: Vec<_> = t
            .errors
            .iter()
            .map(|e| (e.owner.as_str(), e.code, e.message.as_str()))
            .collect();
        assert_eq!(
            got,
            [
                ("L::D", "E31", "division by zero"),
                ("L::M", "E31", "remainder by zero"),
                ("L::A", "E31", "integer literal arithmetic overflows 256 bits"),
                ("L::S", "E31", "integer literal arithmetic overflows 256 bits"),
            ]
        );
        assert_eq!(t.constants.len(), 2);
    }

    #[test]
    fn literal_fit_includes_the_signed_minimum() {
        assert!(fits(U256::from(128u16), true, 8, true));
        assert!(!fits(U256::from(129u16), true, 8, true));
        assert!(!fits(U256::from(128u16), false, 8, true));
        assert!(fits(U256::from(255u16), false, 8, false));
        assert_eq!(mobile(U256::from(256u16)), Ty::uint(16));
    }
}
