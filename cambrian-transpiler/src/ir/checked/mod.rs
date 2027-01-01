// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! Checked IR: typed trees for constants, pure functions and routes.
//!
//! Every node carries its [`Ty`] and the [`ExprId`] of the source node it came
//! from. Children are owned and stored in evaluation order. Integer conversions
//! the target performs are explicit [`Conversion`] nodes, so a printer never
//! re-derives them.

mod check;
mod select;

pub use check::{check_one_route, check_program, check_specs, CheckError};
pub(crate) use check::{address_order_message, EMPTY_STRING_ADDRESS};
pub use select::{select_pure_fn, select_route, Rejection};

use crate::analysis::builtin_registry::BuiltinId;
use crate::ast::{BinOp, ExprId, UnaryOp};
use crate::target::Domain;
use cambrian_core::U256;
use std::collections::{HashMap, HashSet};

use super::cast::ExplicitCast;
use super::ty::{DeclarationScope, NominalTypeId, Ty};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct BindingId(pub u32);

#[derive(Debug, Clone, PartialEq)]
pub struct Binding {
    pub name: String,
    pub ty: Ty,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Conversion {
    /// Every source value is representable in the target type.
    Widen,
    /// Keeps the low bits of the target width, reinterpreting the sign. This is
    /// the cast `main` prints when a slot is narrower than the value.
    Truncate,
    /// Same-sign narrowing that panics `0x11` when the value is out of range:
    /// a `std::math` result taken back to its operand type `T`.
    Check,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct PureFnRef {
    pub library: Option<String>,
    pub name: String,
}

#[derive(Debug, Clone, PartialEq)]
pub enum Callee {
    Pure(PureFnRef),
    /// Arguments of a method builtin start with the receiver.
    Builtin(BuiltinId),
    /// An invariant's `derived` query, called in that invariant.
    Query(String),
    /// In a specification: a route of the subject (`instance: None`) or of a
    /// peer / invariant instance, called for its result.
    Route { instance: Option<String>, route: String },
    /// In an invariant `check` / `assume`: the action trace of the run so far.
    Trace(TraceRead),
}

/// A `trace::` read (I15 admits exactly these).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum TraceRead {
    /// `trace::length`: actions run so far.
    Length,
    /// `trace::count(route)`: runs of one action.
    Count(String),
    /// `trace::lastWas(route)`: whether the last action was `route`.
    LastWas(String),
}

#[derive(Debug, Clone, PartialEq)]
pub enum Binder {
    Bind(BindingId),
    Wildcard,
    Tuple(Vec<Binder>),
}

#[derive(Debug, Clone, PartialEq)]
pub enum ArmPattern {
    Variant { name: String, fields: Vec<Binder> },
    Int(U256),
    Bool(bool),
    Some(Binder),
    None,
    Bind(BindingId),
    Wildcard,
}

#[derive(Debug, Clone, PartialEq)]
pub struct Arm {
    pub pattern: ArmPattern,
    pub body: TExpr,
}

#[derive(Debug, Clone, PartialEq)]
pub enum TExprKind {
    Int {
        value: U256,
        negative: bool,
    },
    Bool(bool),
    Str(String),
    /// A `b"…"` literal (dynamic `bytes`).
    Bytes(Vec<u8>),
    Local(BindingId),
    /// A library constant.
    Const {
        library: String,
        name: String,
    },
    Unary(UnaryOp, Box<TExpr>),
    Binary(BinOp, Box<TExpr>, Box<TExpr>),
    Convert(Conversion, Box<TExpr>),
    Cast(ExplicitCast, Box<TExpr>),
    If(Box<TExpr>, Box<TExpr>, Box<TExpr>),
    Let {
        binder: Binder,
        value: Box<TExpr>,
        body: Box<TExpr>,
    },
    Match(Box<TExpr>, Vec<Arm>),
    Tuple(Vec<TExpr>),
    /// `array(a, b, ..)`: a fresh `Vec`, elements in source order.
    Array(Vec<TExpr>),
    TupleField(Box<TExpr>, usize),
    Field(Box<TExpr>, String),
    Some(Box<TExpr>),
    None,
    /// Fields in source order, which is evaluation order.
    Record {
        id: NominalTypeId,
        fields: Vec<(String, TExpr)>,
    },
    Variant {
        id: NominalTypeId,
        variant: String,
        args: Vec<TExpr>,
    },
    Call(Callee, Vec<TExpr>),
    /// `map[key]` read in place through a storage `HashMap` parameter or member.
    MapRead(Box<TExpr>, Box<TExpr>),
    /// `xs[i]` on a `Vec`; an index past the end fails.
    VecIndex(Box<TExpr>, Box<TExpr>),
    /// `it.<stages>.fold(init, |acc, x| body)`; the expression's type is the
    /// accumulator's.
    Fold(Box<Fold>),
    /// `m.keys()` / `m.keys().collect()` of a map: its key array.
    MapKeys(Box<TExpr>),
    /// `for x in it { body }`: a `Vec` of `body` per element.
    Collect(Box<Collect>),
    /// `map.exists(key)` on the same places as [`TExprKind::MapRead`].
    MapContains(Box<TExpr>, Box<TExpr>),
    /// A read of a contract member at a version of the current phase.
    State {
        member: String,
        version: StateVersion,
    },
    /// A constant declared in the route's entity.
    EntityConst {
        entity: String,
        name: String,
    },
    /// `msg::<field>`.
    Msg(String),
    /// `sys::<field>`.
    Sys(String),
    /// `Entity.address(identity args)`; the arguments follow the identity members.
    EntityAddress {
        entity: String,
        args: Vec<TExpr>,
    },
    /// In a specification (test, fuzz, property, invariant): a member of the
    /// subject (`instance: None`) or of a peer / invariant instance, as the
    /// contract holds it at that step.
    Observed {
        instance: Option<String>,
        member: String,
    },
}

/// Which state of the current phase a member read sees (C28): a plain `m` reads
/// the state the phase began with, `^m` the state after its commit.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StateVersion {
    Entry,
    Committed,
}

#[derive(Debug, Clone, PartialEq)]
pub struct TExpr {
    pub id: ExprId,
    pub ty: Ty,
    pub kind: TExprKind,
}

#[derive(Debug, Clone, PartialEq)]
pub struct CheckedFn {
    pub library: Option<String>,
    pub name: String,
    pub params: Vec<BindingId>,
    pub result: Ty,
    pub body: TExpr,
    /// Indexed by [`BindingId`]; parameters first, then `let` and pattern
    /// bindings in the order the checker meets them.
    pub bindings: Vec<Binding>,
    /// The bindings introduced by `let` (not parameters or match arms).
    pub let_bindings: Vec<BindingId>,
}

#[derive(Debug, Clone, PartialEq)]
pub struct CheckedConst {
    pub owner: DeclarationScope,
    pub name: String,
    pub ty: Ty,
    pub value: TExpr,
}

/// A member's declared default value, checked in its entity's scope.
#[derive(Debug, Clone, PartialEq)]
pub struct CheckedDefault {
    pub entity: String,
    pub member: String,
    pub value: TExpr,
    pub bindings: Vec<Binding>,
    /// The source is `none`, `[]` or `{}`: the type's zero value, which a
    /// fresh contract's storage already holds.
    pub zero: bool,
}

#[derive(Debug, Clone, PartialEq)]
pub enum ThrowTarget {
    Code(u32),
    Custom { name: String, args: Vec<TExpr> },
}

#[derive(Debug, Clone, PartialEq)]
pub enum Sender {
    /// `from m_x`: an address member.
    Member(String),
    /// `from Entity(identity args)`.
    Entity { entity: String, args: Vec<TExpr> },
}

#[derive(Debug, Clone, PartialEq)]
pub enum Guard {
    Where { cond: TExpr, throw: ThrowTarget },
    From { sender: Sender, throw: Option<ThrowTarget> },
}

/// Where a message goes: a route of an entity in the program, a route of an
/// `extern entity`, or a plain value transfer.
#[derive(Debug, Clone, PartialEq)]
pub enum MessageTarget {
    Entity(String),
    Extern(String),
    /// A message whose receiver type is not known statically (`address` dest).
    Untyped,
}

/// Which upgrade action (`evm::upgradeTo` / `evm::upgradeToAndCall`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UpgradeKind {
    To,
    ToAndCall,
}

impl UpgradeKind {
    pub fn of(name: &str) -> Option<Self> {
        match name {
            "upgradeTo" => Some(UpgradeKind::To),
            "upgradeToAndCall" => Some(UpgradeKind::ToAndCall),
            _ => None,
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
pub enum Action {
    Let(Binder, TExpr),
    /// `let some(x) = e`: fails when `e` is `none`, else binds its payload.
    LetSome(Binder, TExpr),
    /// `let none = e`: fails when `e` is `some`.
    LetNone(TExpr),
    /// A platform action with no effect in the domain, kept as a comment.
    Note(String),
    /// A namespaced platform effect (`gosh::commit()`), as source text; no
    /// effect in the domain, kept as a comment.
    PlatformEffect(String),
    /// An EVM implementation upgrade of an upgradeable entity:
    /// `evm::upgradeTo(target, expectedCodeHash)` (operand `bytes32`) or
    /// `evm::upgradeToAndCall(target, data)` (operand `bytes`).
    Upgrade {
        kind: UpgradeKind,
        target: TExpr,
        operand: TExpr,
    },
    If(TExpr, Vec<Action>, Vec<Action>),
    For(Binder, Iter, Vec<Action>),
    Return(Vec<TExpr>),
    Throw(ThrowTarget),
    Emit {
        event: String,
        args: Vec<TExpr>,
    },
    /// `msg(args) ~> dest` (`message: Some`) or a value transfer `~> dest`.
    Send {
        message: Option<(String, MessageTarget)>,
        args: Vec<TExpr>,
        dest: TExpr,
        value: Option<TExpr>,
        /// Calldata of a value transfer (`with { data: d }`); `None` on a message.
        data: Option<TExpr>,
        /// `on revert throw …` (plan `typed-call-failure-remap`): a failed call
        /// aborts the route with this error instead of the callee's. Only on a
        /// message (`message: Some`).
        on_revert: Option<ThrowTarget>,
    },
    /// `var x = msg(args) ~> dest`.
    Capture {
        binding: BindingId,
        message: String,
        target: MessageTarget,
        args: Vec<TExpr>,
        dest: TExpr,
        value: Option<TExpr>,
        /// As on [`Action::Send`].
        on_revert: Option<ThrowTarget>,
    },
    Deploy {
        entity: String,
        args: Vec<TExpr>,
        value: Option<TExpr>,
    },
    CallRoute {
        name: String,
        args: Vec<TExpr>,
    },
}

/// Every expression of `actions`, nested blocks included, in source order.
/// A piece of a `std::str::format` template.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FormatPiece {
    Text(String),
    /// `{}` / `{:w}` / `{:0w}`: one value, at least `width` characters wide.
    /// Integers align right, zero-padded after the sign under `zero`; strings
    /// align left and ignore `zero` (as in Rust).
    Hole { width: usize, zero: bool },
}

/// The widest `{:w}` a template may ask for.
pub const FORMAT_MAX_WIDTH: usize = 78;

/// Parses the Rust format subset `{}`, `{:w}`, `{:0w}`, `{{`, `}}`.
pub fn format_pieces(s: &str) -> Option<Vec<FormatPiece>> {
    let mut pieces = Vec::new();
    let mut text = String::new();
    let mut chars = s.chars().peekable();
    while let Some(c) = chars.next() {
        match c {
            '{' if chars.peek() == Some(&'{') => {
                chars.next();
                text.push('{');
            }
            '}' if chars.peek() == Some(&'}') => {
                chars.next();
                text.push('}');
            }
            '}' => return None,
            '{' => {
                let mut spec = String::new();
                loop {
                    match chars.next()? {
                        '}' => break,
                        c => spec.push(c),
                    }
                }
                let spec = match spec.strip_prefix(':') {
                    Some(rest) => rest,
                    None if spec.is_empty() => "",
                    None => return None,
                };
                let (zero, digits) = match spec.strip_prefix('0') {
                    Some(rest) => (true, rest),
                    None => (false, spec),
                };
                if !digits.chars().all(|c| c.is_ascii_digit()) {
                    return None;
                }
                let width = if digits.is_empty() { 0 } else { digits.parse().ok()? };
                if width > FORMAT_MAX_WIDTH {
                    return None;
                }
                if !text.is_empty() {
                    pieces.push(FormatPiece::Text(std::mem::take(&mut text)));
                }
                pieces.push(FormatPiece::Hole { width, zero });
            }
            c => text.push(c),
        }
    }
    if !text.is_empty() {
        pieces.push(FormatPiece::Text(text));
    }
    Some(pieces)
}

pub fn action_exprs<'r>(actions: &'r [Action], out: &mut Vec<&'r TExpr>) {
    for a in actions {
        match a {
            Action::Let(_, e) | Action::LetSome(_, e) | Action::LetNone(e) => out.push(e),
            Action::Note(_) | Action::PlatformEffect(_) | Action::Throw(ThrowTarget::Code(_)) => {}
            Action::Throw(ThrowTarget::Custom { args, .. }) => out.extend(args),
            Action::If(c, t, f) => {
                out.push(c);
                action_exprs(t, out);
                action_exprs(f, out);
            }
            Action::For(_, it, body) => {
                out.extend(it.operands());
                action_exprs(body, out);
            }
            Action::Return(vs) | Action::Emit { args: vs, .. } | Action::CallRoute { args: vs, .. } => {
                out.extend(vs)
            }
            Action::Send { args, dest, value, data, on_revert, .. } => {
                out.push(dest);
                out.extend(args.iter().chain(value).chain(data));
                if let Some(ThrowTarget::Custom { args, .. }) = on_revert {
                    out.extend(args);
                }
            }
            Action::Capture { args, dest, value, on_revert, .. } => {
                out.push(dest);
                out.extend(args.iter().chain(value));
                if let Some(ThrowTarget::Custom { args, .. }) = on_revert {
                    out.extend(args);
                }
            }
            Action::Deploy { args, value, .. } => out.extend(args.iter().chain(value)),
            Action::Upgrade { target, operand, .. } => {
                out.push(target);
                out.push(operand);
            }
        }
    }
}

/// What a `for` action iterates, each operand evaluated once before the loop.
#[derive(Debug, Clone, PartialEq)]
pub enum Iter {
    /// The elements of a `Vec` in memory, first to last.
    Vec(TExpr),
    /// `start..end`, empty when `start >= end` (C31).
    Range(TExpr, TExpr),
    /// `m.keys()` of a map parameter, in its key array's order.
    Keys(TExpr),
    /// `m.values()` of a map parameter: `m[k]` for each key, in that order.
    Values(TExpr),
    /// A map parameter iterated directly: `(k, m[k])` for each key, in that order.
    Entries(TExpr),
}

/// One `filter` / `map` stage of an iterator chain, over the element bound
/// by its binder.
#[derive(Debug, Clone, PartialEq)]
pub enum Stage {
    Filter(Binder, TExpr),
    Map(Binder, TExpr),
    /// At most `n` elements pass; `n` is evaluated with the chain, before the init.
    Take(TExpr),
    /// Pairs each element with the number of elements that reached this stage before it.
    Enumerate,
}

impl Stage {
    fn operand(&self) -> Option<&TExpr> {
        match self {
            Stage::Filter(_, e) | Stage::Map(_, e) | Stage::Take(e) => Some(e),
            Stage::Enumerate => None,
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct Fold {
    pub iter: Iter,
    pub stages: Vec<Stage>,
    pub init: TExpr,
    pub acc: Binder,
    pub item: Binder,
    pub body: TExpr,
}

#[derive(Debug, Clone, PartialEq)]
pub struct Collect {
    pub iter: Iter,
    pub stages: Vec<Stage>,
    pub item: Binder,
    pub body: TExpr,
}

impl Iter {
    pub fn operands(&self) -> Vec<&TExpr> {
        match self {
            Iter::Vec(xs) | Iter::Keys(xs) | Iter::Values(xs) | Iter::Entries(xs) => vec![xs],
            Iter::Range(lo, hi) => vec![lo, hi],
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
pub enum Update {
    Value(TExpr),
    /// `m.push(x)` on a `Vec` member: the element `x`, under the transform's
    /// `let`s.
    Push(TExpr),
    /// A `let` in a map transform binds with a [`Binder`].
    Map(Vec<crate::ir::place::StorageOp<TExpr, Binder>>),
}

#[derive(Debug, Clone, PartialEq)]
pub struct CheckedTransform {
    pub member: String,
    /// The member's type.
    pub ty: Ty,
    /// The transform's own names for the route parameters (`in r(a, _)`).
    pub params: Vec<Binder>,
    pub update: Update,
}

#[derive(Debug, Clone, PartialEq)]
pub struct CheckedPhase {
    /// `None` for an unphased body.
    pub name: Option<String>,
    pub guards: Vec<Guard>,
    /// In temporal order: a transform reading `^m` comes after `m`'s.
    pub transforms: Vec<CheckedTransform>,
    pub actions: Vec<Action>,
}

#[derive(Debug, Clone, PartialEq)]
pub struct CheckedRoute {
    pub entity: String,
    pub name: String,
    pub params: Vec<BindingId>,
    pub result: Option<Ty>,
    /// Route-level `from` and `where` clauses, `from` first, each in source order.
    pub guards: Vec<Guard>,
    pub phases: Vec<CheckedPhase>,
    pub bindings: Vec<Binding>,
    /// The root of each `@macro(..)` expansion in this route: the expansion is
    /// the macro's body under one `Let` per parameter (outermost first). A
    /// printer may call the macro instead of printing the expansion; the
    /// expansion itself stays the meaning.
    pub macro_roots: std::collections::HashMap<ExprId, MacroRoot>,
}

/// An `@macro(..)` expansion root (see [`CheckedRoute::macro_roots`]).
#[derive(Debug, Clone, PartialEq)]
pub struct MacroRoot {
    pub name: String,
    pub params: usize,
}

/// A route the selection rule leaves on the legacy printers.
#[derive(Debug, Clone, PartialEq)]
pub struct UnselectedRoute {
    pub entity: String,
    pub name: String,
    pub reason: &'static str,
}

/// A pure function the selection rule leaves on the legacy printer.
#[derive(Debug, Clone, PartialEq)]
pub struct Unselected {
    pub library: Option<String>,
    pub name: String,
    pub reason: Rejection,
}

/// One specification declaration on the checked IR (P11b-6e-2): every
/// specification position it checked, keyed by the source expression's id, and
/// the positions it does not check yet with the reason.
#[derive(Debug, Clone, PartialEq)]
pub struct CheckedSpec {
    /// `test "name"`, `fuzz "name"`, `property "name"` or `invariant "name"`.
    pub owner: String,
    /// The entity under test (`None` for a multi-instance invariant).
    pub subject: Option<String>,
    pub exprs: HashMap<ExprId, TExpr>,
    pub unchecked: Vec<(ExprId, &'static str)>,
    /// The keys of a map-literal pin `{ k => v }`, by the literal's id and the
    /// key's source text (the parser keeps keys as text).
    pub map_keys: HashMap<(ExprId, String), TExpr>,
    /// Storage-map seeds are not first-class map values. Retain the checked
    /// occurrence even when the literal has no rows to supply a key.
    pub empty_map_pins: std::collections::HashSet<ExprId>,
    pub bindings: Vec<Binding>,
}

impl CheckedSpec {
    /// The checked form of the source expression `id`: a position, or a
    /// sub-expression of one (the harness splits `some(v)`, record and map
    /// values). The outermost node with that id carries the position's type.
    pub fn expr(&self, id: ExprId) -> Option<&TExpr> {
        fn find(e: &TExpr, id: ExprId) -> Option<&TExpr> {
            if e.id == id {
                return Some(e);
            }
            e.children().into_iter().find_map(|c| find(c, id))
        }
        self.exprs.get(&id).or_else(|| self.exprs.values().find_map(|e| find(e, id)))
    }
}

#[derive(Debug, Clone, PartialEq, Default)]
pub struct CheckedSpecs {
    pub specs: Vec<CheckedSpec>,
    pub errors: Vec<CheckError>,
}

#[derive(Debug, Clone, PartialEq)]
pub struct TypedProgram {
    pub domain: Domain,
    pub constants: Vec<CheckedConst>,
    /// Member defaults (`m: T = value`), checked against the member's type.
    /// An empty map default (`{}`) is the map's zero value and is not listed.
    pub defaults: Vec<CheckedDefault>,
    pub pure_fns: Vec<CheckedFn>,
    pub unselected: Vec<Unselected>,
    pub routes: Vec<CheckedRoute>,
    pub unselected_routes: Vec<UnselectedRoute>,
    pub errors: Vec<CheckError>,
    /// Checked pure functions whose body cannot fail on this domain.
    pub total_fns: HashSet<PureFnRef>,
}

impl TypedProgram {
    pub fn pure_fn(&self, library: Option<&str>, name: &str) -> Option<&CheckedFn> {
        self.pure_fns
            .iter()
            .find(|f| f.library.as_deref() == library && f.name == name)
    }

    pub fn default(&self, entity: &str, member: &str) -> Option<&CheckedDefault> {
        self.defaults
            .iter()
            .find(|d| d.entity == entity && d.member == member)
    }

    pub fn route(&self, entity: &str, name: &str) -> Option<&CheckedRoute> {
        self.routes
            .iter()
            .find(|r| r.entity == entity && r.name == name)
    }
}

impl Iter {
    fn operands_mut(&mut self) -> Vec<&mut TExpr> {
        match self {
            Iter::Vec(xs) | Iter::Keys(xs) | Iter::Values(xs) | Iter::Entries(xs) => vec![xs],
            Iter::Range(lo, hi) => vec![lo, hi],
        }
    }
}

impl Stage {
    fn operand_mut(&mut self) -> Option<&mut TExpr> {
        match self {
            Stage::Filter(_, e) | Stage::Map(_, e) | Stage::Take(e) => Some(e),
            Stage::Enumerate => None,
        }
    }
}

impl TExpr {
    /// [`TExpr::children`], mutable.
    pub fn children_mut(&mut self) -> Vec<&mut TExpr> {
        match &mut self.kind {
            TExprKind::Int { .. }
            | TExprKind::Bool(_)
            | TExprKind::Str(_)
            | TExprKind::Bytes(_)
            | TExprKind::Local(_)
            | TExprKind::Const { .. }
            | TExprKind::None
            | TExprKind::State { .. }
            | TExprKind::Observed { .. }
            | TExprKind::EntityConst { .. }
            | TExprKind::Msg(_)
            | TExprKind::Sys(_) => Vec::new(),
            TExprKind::Unary(_, a)
            | TExprKind::MapKeys(a)
            | TExprKind::Convert(_, a)
            | TExprKind::Cast(_, a)
            | TExprKind::TupleField(a, _)
            | TExprKind::Field(a, _)
            | TExprKind::Some(a) => vec![a],
            TExprKind::Binary(_, a, b)
            | TExprKind::MapRead(a, b)
            | TExprKind::VecIndex(a, b)
            | TExprKind::MapContains(a, b)
            | TExprKind::Let {
                value: a, body: b, ..
            } => vec![a, b],
            TExprKind::If(c, t, e) => vec![c, t, e],
            TExprKind::Match(s, arms) => std::iter::once(&mut **s).chain(arms.iter_mut().map(|a| &mut a.body)).collect(),
            TExprKind::Tuple(xs)
            | TExprKind::Variant { args: xs, .. }
            | TExprKind::Array(xs)
            | TExprKind::Call(_, xs)
            | TExprKind::EntityAddress { args: xs, .. } => xs.iter_mut().collect(),
            TExprKind::Record { fields, .. } => fields.iter_mut().map(|(_, v)| v).collect(),
            TExprKind::Fold(fold) => {
                let Fold { iter, stages, init, body, .. } = &mut **fold;
                iter.operands_mut()
                    .into_iter()
                    .chain(stages.iter_mut().filter_map(Stage::operand_mut))
                    .chain([init, body])
                    .collect()
            }
            TExprKind::Collect(c) => {
                let Collect { iter, stages, body, .. } = &mut **c;
                iter.operands_mut()
                    .into_iter()
                    .chain(stages.iter_mut().filter_map(Stage::operand_mut))
                    .chain([body])
                    .collect()
            }
        }
    }

    /// The nodes directly below this one, in evaluation order.
    pub fn children(&self) -> Vec<&TExpr> {
        match &self.kind {
            TExprKind::Int { .. }
            | TExprKind::Bool(_)
            | TExprKind::Str(_)
            | TExprKind::Bytes(_)
            | TExprKind::Local(_)
            | TExprKind::Const { .. }
            | TExprKind::None
            | TExprKind::State { .. }
            | TExprKind::Observed { .. }
            | TExprKind::EntityConst { .. }
            | TExprKind::Msg(_)
            | TExprKind::Sys(_) => Vec::new(),
            TExprKind::Unary(_, a)
            | TExprKind::MapKeys(a)
            | TExprKind::Convert(_, a)
            | TExprKind::Cast(_, a)
            | TExprKind::TupleField(a, _)
            | TExprKind::Field(a, _)
            | TExprKind::Some(a) => vec![a],
            TExprKind::Binary(_, a, b)
            | TExprKind::MapRead(a, b)
            | TExprKind::VecIndex(a, b)
            | TExprKind::MapContains(a, b)
            | TExprKind::Let {
                value: a, body: b, ..
            } => vec![a, b],
            TExprKind::If(c, t, e) => vec![c, t, e],
            TExprKind::Match(s, arms) => std::iter::once(&**s).chain(arms.iter().map(|a| &a.body)).collect(),
            TExprKind::Tuple(xs)
            | TExprKind::Variant { args: xs, .. }
            | TExprKind::Array(xs)
            | TExprKind::Call(_, xs)
            | TExprKind::EntityAddress { args: xs, .. } => xs.iter().collect(),
            TExprKind::Record { fields, .. } => fields.iter().map(|(_, v)| v).collect(),
            TExprKind::Fold(fold) => fold
                .iter
                .operands()
                .into_iter()
                .chain(fold.stages.iter().filter_map(Stage::operand))
                .chain([&fold.init, &fold.body])
                .collect(),
            TExprKind::Collect(c) => c
                .iter
                .operands()
                .into_iter()
                .chain(c.stages.iter().filter_map(Stage::operand))
                .chain([&c.body])
                .collect(),
        }
    }

    /// Whether `f` holds for this node or any node below it.
    pub fn any(&self, f: &mut impl FnMut(&TExpr) -> bool) -> bool {
        if f(self) {
            return true;
        }
        match &self.kind {
            TExprKind::Int { .. }
            | TExprKind::Bool(_)
            | TExprKind::Str(_)
            | TExprKind::Bytes(_)
            | TExprKind::Local(_)
            | TExprKind::Const { .. }
            | TExprKind::None
            | TExprKind::State { .. }
            | TExprKind::Observed { .. }
            | TExprKind::EntityConst { .. }
            | TExprKind::Msg(_)
            | TExprKind::Sys(_) => false,
            TExprKind::Unary(_, a)
            | TExprKind::MapKeys(a)
            | TExprKind::Convert(_, a)
            | TExprKind::Cast(_, a)
            | TExprKind::TupleField(a, _)
            | TExprKind::Field(a, _)
            | TExprKind::Some(a) => a.any(f),
            TExprKind::Binary(_, a, b)
            | TExprKind::MapRead(a, b)
            | TExprKind::VecIndex(a, b)
            | TExprKind::MapContains(a, b)
            | TExprKind::Let {
                value: a, body: b, ..
            } => a.any(f) || b.any(f),
            TExprKind::If(c, t, e) => c.any(f) || t.any(f) || e.any(f),
            TExprKind::Match(s, arms) => s.any(f) || arms.iter().any(|a| a.body.any(f)),
            TExprKind::Tuple(xs)
            | TExprKind::Variant { args: xs, .. }
            | TExprKind::Array(xs)
            | TExprKind::Call(_, xs)
            | TExprKind::EntityAddress { args: xs, .. } => xs.iter().any(|x| x.any(f)),
            TExprKind::Record { fields, .. } => fields.iter().any(|(_, v)| v.any(f)),
            TExprKind::Fold(fold) => {
                fold.iter.operands().into_iter().any(|x| x.any(f))
                    || fold.stages.iter().filter_map(Stage::operand).any(|e| e.any(f))
                    || fold.init.any(f)
                    || fold.body.any(f)
            }
            TExprKind::Collect(c) => {
                c.iter.operands().into_iter().any(|x| x.any(f))
                    || c.stages.iter().filter_map(Stage::operand).any(|e| e.any(f))
                    || c.body.any(f)
            }
        }
    }
}

/// Whether evaluating `e` cannot fail on EVM: no checked arithmetic, checked
/// narrowing, division, call that can fail, or external read. Only failing
/// operands need an order (`LANGUAGE.md`, "Evaluation order").
pub fn cannot_fail(e: &TExpr, total_fns: &HashSet<PureFnRef>) -> bool {
    cannot_fail_with(e, total_fns, &|_| false)
}

/// [`cannot_fail`], with the nodes `safe` accepts known not to fail (an
/// index the enclosing loop keeps in bounds).
pub fn cannot_fail_with(e: &TExpr, total_fns: &HashSet<PureFnRef>, safe: &dyn Fn(&TExpr) -> bool) -> bool {
    if safe(e) {
        return true;
    }
    let cannot_fail = |x: &TExpr, t: &HashSet<PureFnRef>| cannot_fail_with(x, t, safe);
    let all = |xs: &[TExpr]| xs.iter().all(|x| cannot_fail(x, total_fns));
    match &e.kind {
        TExprKind::Int { .. }
        | TExprKind::Bool(_)
        | TExprKind::Str(_)
        | TExprKind::Bytes(_)
        | TExprKind::Local(_)
        | TExprKind::Const { .. }
        | TExprKind::State { .. }
        | TExprKind::Observed { .. }
        | TExprKind::EntityConst { .. }
        | TExprKind::Msg(_)
        | TExprKind::Sys(_)
        | TExprKind::None => true,
        TExprKind::Unary(UnaryOp::Not, a) => cannot_fail(a, total_fns),
        TExprKind::Unary(..) => false,
        TExprKind::Binary(op, a, b) => {
            matches!(
                op,
                BinOp::Eq
                    | BinOp::Ne
                    | BinOp::Lt
                    | BinOp::Le
                    | BinOp::Gt
                    | BinOp::Ge
                    | BinOp::And
                    | BinOp::Or
                    | BinOp::BitAnd
                    | BinOp::BitOr
                    | BinOp::BitXor
                    | BinOp::WrappingAdd
                    | BinOp::WrappingSub
                    | BinOp::WrappingMul
            ) && cannot_fail(a, total_fns)
                && cannot_fail(b, total_fns)
        }
        TExprKind::Convert(c, a) => *c != Conversion::Check && cannot_fail(a, total_fns),
        TExprKind::Cast(c, a) => {
            let lossless = match c {
                ExplicitCast::Integer { .. } => c.integer_is_lossless() == Some(true),
                ExplicitCast::AddressToInteger { target_bits } => *target_bits >= 160,
                _ => true,
            };
            lossless && cannot_fail(a, total_fns)
        }
        TExprKind::If(c, t, f) => [c, t, f].iter().all(|x| cannot_fail(x, total_fns)),
        TExprKind::Let { value, body, .. } => {
            cannot_fail(value, total_fns) && cannot_fail(body, total_fns)
        }
        TExprKind::Field(a, _) | TExprKind::TupleField(a, _) | TExprKind::Some(a) | TExprKind::MapKeys(a) => {
            cannot_fail(a, total_fns)
        }
        TExprKind::Tuple(xs) | TExprKind::Array(xs) | TExprKind::Variant { args: xs, .. } => all(xs),
        TExprKind::Record { fields, .. } => fields.iter().all(|(_, v)| cannot_fail(v, total_fns)),
        TExprKind::MapRead(m, k) | TExprKind::MapContains(m, k) => {
            cannot_fail(m, total_fns) && cannot_fail(k, total_fns)
        }
        TExprKind::Call(Callee::Pure(f), args) => total_fns.contains(f) && all(args),
        // A query runs its own calls, which can revert.
        TExprKind::Call(Callee::Query(_) | Callee::Route { .. }, _) => false,
        TExprKind::Call(Callee::Trace(_), _) => true,
        TExprKind::Call(
            Callee::Builtin(BuiltinId::Hash | BuiltinId::Len | BuiltinId::Evm(_) | BuiltinId::Sha256Bytes),
            args,
        ) => all(args),
        TExprKind::Call(Callee::Builtin(_), _)
        | TExprKind::VecIndex(..)
        | TExprKind::Fold(..)
        | TExprKind::Collect(..)
        | TExprKind::Match(..)
        | TExprKind::EntityAddress { .. } => false,
    }
}
