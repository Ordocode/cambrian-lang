// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! Storage places and the storage operations a member transform performs
//! (Checked IR layer 2, P11a).
//!
//! A member transform body is lowered to a list of [`StorageOp`]s on
//! [`Place`]s. The lowering is generic over the expression type `E`: the shape
//! stage keeps `&ast::Expr` operands, so validation and the printers decide
//! the shape of a body from one definition. The accepted shapes are exactly
//! the ones this module lowers; everything else is refused by E17 / L15.
//!
//! A transform body is the member's new value, so every operation acts on the
//! member itself. A nested map is written through its value,
//! `m.update(k, m[k].update(j, v))`, which lowers to operations on `m[k]`.

use crate::ast::{Expr, ExprKind, Member, Pattern, Type};

/// A location in contract storage.
#[derive(Debug, Clone, PartialEq)]
pub enum Place<E> {
    Member(String),
    Index(Box<Place<E>>, E),
}

impl<E> Place<E> {
    pub fn root(&self) -> &str {
        match self {
            Place::Member(name) => name,
            Place::Index(base, _) => base.root(),
        }
    }

    /// Number of `Index` steps below the member.
    pub fn depth(&self) -> usize {
        match self {
            Place::Member(_) => 0,
            Place::Index(base, _) => base.depth() + 1,
        }
    }
}

/// One step of a member transform, in source order.
#[derive(Debug, Clone, PartialEq)]
pub enum StorageOp<E, P = Pattern> {
    MapInsert(Place<E>, E, E),
    MapUpdate(Place<E>, E, E),
    MapRemove(Place<E>, E),
    /// An empty map (`{}` / `HashMap::new()`); only valid in the constructor.
    MapClear(Place<E>),
    /// Operations on the nested map `map[key]`, whose ops act on
    /// `Place::Index(map, key)`.
    Entry(Place<E>, E, Vec<StorageOp<E, P>>),
    /// `let name = <map place>`: in the inner ops, `name` denotes the place
    /// the expression names.
    Alias(String, E, Vec<StorageOp<E, P>>),
    /// A `let` whose value is not a map place, scoping the inner ops.
    Let(P, E, Vec<StorageOp<E, P>>),
    If(E, Vec<StorageOp<E, P>>, Option<Vec<StorageOp<E, P>>>),
}

impl<E, P> StorageOp<E, P> {
    /// Visit this op and every op nested in it.
    pub fn walk<'s>(&'s self, f: &mut dyn FnMut(&'s StorageOp<E, P>)) {
        f(self);
        match self {
            StorageOp::Entry(_, _, ops) | StorageOp::Alias(_, _, ops) | StorageOp::Let(_, _, ops) => {
                ops.iter().for_each(|op| op.walk(f))
            }
            StorageOp::If(_, then_ops, else_ops) => {
                then_ops.iter().chain(else_ops.iter().flatten()).for_each(|op| op.walk(f))
            }
            _ => {}
        }
    }

    /// A write that replaces a whole nested map (`m.update(k, other)` on a
    /// `HashMap<K, HashMap<..>>` member): a Solidity mapping can be neither
    /// copied nor cleared.
    pub fn replaces_nested_map(&self, member_ty: &Type) -> bool {
        match self {
            StorageOp::MapInsert(place, ..) | StorageOp::MapUpdate(place, ..) => {
                map_levels(member_ty) > place.depth() + 1
            }
            // A fresh inner map (`m.update(k, {}.insert(..))`) clears `m[k]`.
            StorageOp::MapClear(place) => place.depth() > 0,
            _ => false,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ShapeError {
    /// The body is not a sequence of map operations on the member.
    Unrecognised,
    /// The body starts from an empty map outside the constructor.
    ResetOutsideConstructor,
    /// A map operation before the last expression of a block: the block's
    /// value is its last expression, so the operation would be discarded.
    DiscardedOperation,
}

/// `HashMap` nesting levels of a member type (`HashMap<K, HashMap<J, V>>` is 2).
pub fn map_levels(ty: &Type) -> usize {
    match ty {
        Type::Generic(name, params) if name == "HashMap" && params.len() == 2 => {
            1 + map_levels(&params[1])
        }
        _ => 0,
    }
}

/// The element a transform on the `Vec` member `member` appends: its body with
/// the tail `member.push(x)` (V76: after `let`s only) replaced by `x`.
pub(crate) fn pushed_element(e: &Expr, member: &str) -> Option<Expr> {
    let kind = match &e.kind {
        ExprKind::Let(p, v, body) => {
            ExprKind::Let(p.clone(), v.clone(), Box::new(pushed_element(body, member)?))
        }
        ExprKind::Block(items) => match items.as_slice() {
            [x] => return pushed_element(x, member),
            _ => return None,
        },
        ExprKind::MethodCall(base, name, args)
            if name == "push" && matches!(&base.kind, ExprKind::Ident(n) if n == member) =>
        {
            let [x] = args.as_slice() else { return None };
            return Some(x.clone());
        }
        _ => return None,
    };
    Some(Expr { id: e.id, kind })
}

/// `if m.exists(k) { m[k] } else { {} }`: storage reads an absent key as an
/// empty map, so the value is the place `m[k]`.
pub(crate) fn defaulted_entry(e: &Expr) -> Option<&Expr> {
    let ExprKind::If(cond, then_b, Some(else_b)) = &e.kind else {
        return None;
    };
    let ExprKind::MethodCall(base, method, args) = &cond.kind else {
        return None;
    };
    // The test and the read name the same map and key: otherwise an
    // absent key of the test does not make the read an empty map.
    let ExprKind::Index(read_base, read_key) = &then_b.kind else {
        return None;
    };
    (method == "exists"
        && args.len() == 1
        && matches!(base.kind, ExprKind::Ident(_))
        && read_base == base
        && **read_key == args[0]
        && matches!(else_b.kind, ExprKind::EmptyCollection))
    .then_some(&**then_b)
}

/// Lower the body of a transform on the `HashMap` member `member`, one of
/// the entity's `members`.
pub fn lower_map_transform<'e>(
    member: &str,
    members: &[Member],
    body: &'e Expr,
    in_constructor: bool,
) -> Result<Vec<StorageOp<&'e Expr>>, ShapeError> {
    lower_map_transform_in(member, members, &[], body, in_constructor)
}

/// [`lower_map_transform`] for a transform whose parameters `params` shadow
/// members of the same name.
pub fn lower_map_transform_in<'e>(
    member: &str,
    members: &[Member],
    params: &[Pattern],
    body: &'e Expr,
    in_constructor: bool,
) -> Result<Vec<StorageOp<&'e Expr>>, ShapeError> {
    let mut lowering = MapLowering {
        member,
        members,
        aliases: params
            .iter()
            .filter_map(|p| match p {
                Pattern::Ident(n) => Some((n.clone(), None)),
                _ => None,
            })
            .collect(),
        resets: false,
    };
    let ops = lowering.body(body)?;
    if lowering.resets && !in_constructor {
        return Err(ShapeError::ResetOutsideConstructor);
    }
    Ok(ops)
}

struct MapLowering<'m, 'e> {
    member: &'m str,
    members: &'m [Member],
    /// `let` names in scope, innermost last: a map place (of any member; only
    /// `member` is written), or `None` when the name shadows one with a value.
    aliases: Vec<(String, Option<Place<&'e Expr>>)>,
    resets: bool,
}

impl<'e> MapLowering<'_, 'e> {
    fn body(&mut self, e: &'e Expr) -> Result<Vec<StorageOp<&'e Expr>>, ShapeError> {
        let target = Place::Member(self.member.to_owned());
        match &e.kind {
            ExprKind::Ident(_) if self.place(e).as_ref() == Some(&target) => Ok(Vec::new()),
            ExprKind::MethodCall(..) | ExprKind::EmptyCollection => self.chain(e, &target),
            ExprKind::EnumVariantWithData(..) if is_new_map(e) => self.chain(e, &target),
            ExprKind::If(cond, then_b, else_b) => {
                let then_ops = self.body(then_b)?;
                let else_ops = match else_b {
                    Some(else_b) => Some(self.body(else_b)?),
                    None => None,
                };
                Ok(vec![StorageOp::If(cond, then_ops, else_ops)])
            }
            ExprKind::Block(items) => {
                let Some((last, prelude)) = items.split_last() else {
                    return Err(ShapeError::Unrecognised);
                };
                for item in prelude {
                    if !self.body(item)?.is_empty() {
                        return Err(ShapeError::DiscardedOperation);
                    }
                }
                self.body(last)
            }
            ExprKind::Let(pattern, value, rest) => {
                let alias = match pattern {
                    Pattern::Ident(name) => {
                        let value = defaulted_entry(value).unwrap_or(value);
                        self.place(value).map(|place| (name.clone(), place, value))
                    }
                    _ => None,
                };
                let depth = self.aliases.len();
                match (&alias, pattern) {
                    (Some((name, place, _)), _) => self.aliases.push((name.clone(), Some(place.clone()))),
                    (None, Pattern::Ident(name)) => self.aliases.push((name.clone(), None)),
                    _ => {}
                }
                let rest = self.body(rest);
                self.aliases.truncate(depth);
                let rest = rest?;
                Ok(vec![match alias {
                    Some((name, _, value)) => StorageOp::Alias(name, value, rest),
                    None => StorageOp::Let(pattern.clone(), value, rest),
                }])
            }
            _ => Err(ShapeError::Unrecognised),
        }
    }

    /// Lower a chain of map operations acting on `target`.
    fn chain(
        &mut self,
        e: &'e Expr,
        target: &Place<&'e Expr>,
    ) -> Result<Vec<StorageOp<&'e Expr>>, ShapeError> {
        let ExprKind::MethodCall(base, method, args) = &e.kind else {
            if matches!(e.kind, ExprKind::EmptyCollection) || is_new_map(e) {
                // A fresh inner map (`m.insert(k, {}.insert(..))`) replaces
                // `m[k]`; only a reset of the member itself is restricted.
                self.resets |= target.depth() == 0;
                return Ok(vec![StorageOp::MapClear(target.clone())]);
            }
            return match self.place(e) {
                Some(place) if same_place(&place, target) => Ok(Vec::new()),
                _ => Err(ShapeError::Unrecognised),
            };
        };
        let mut ops = self.chain(base, target)?;
        ops.push(match (method.as_str(), args.as_slice()) {
            ("insert" | "update", [k, v]) => {
                let entry = Place::Index(Box::new(target.clone()), k);
                if entry.depth() < self.levels(target.root()) && self.chain_root_is(v, &entry) {
                    StorageOp::Entry(target.clone(), k, self.chain(v, &entry)?)
                } else if method == "insert" {
                    StorageOp::MapInsert(target.clone(), k, v)
                } else {
                    StorageOp::MapUpdate(target.clone(), k, v)
                }
            }
            ("remove", [k]) => StorageOp::MapRemove(target.clone(), k),
            _ => return Err(ShapeError::Unrecognised),
        });
        Ok(ops)
    }

    fn levels(&self, member: &str) -> usize {
        self.members.iter().find(|m| m.name == member).map_or(0, |m| map_levels(&m.ty))
    }

    /// Whether `e` is a chain of map operations whose base is the place `target`.
    fn chain_root_is(&self, e: &'e Expr, target: &Place<&'e Expr>) -> bool {
        match &e.kind {
            ExprKind::MethodCall(base, method, _)
                if matches!(method.as_str(), "insert" | "update" | "remove") =>
            {
                self.chain_root_is(base, target)
            }
            ExprKind::EmptyCollection => target.depth() > 0,
            _ if is_new_map(e) => target.depth() > 0,
            _ => self.place(e).is_some_and(|place| same_place(&place, target)),
        }
    }

    /// The map place an expression names, if any.
    fn place(&self, e: &'e Expr) -> Option<Place<&'e Expr>> {
        match &e.kind {
            ExprKind::Ident(name) => match self.aliases.iter().rev().find(|(alias, _)| alias == name) {
                Some((_, place)) => place.clone(),
                None => (self.levels(name) > 0).then(|| Place::Member(name.clone())),
            },
            ExprKind::Index(base, key) => {
                let base = self.place(base)?;
                (base.depth() + 1 < self.levels(base.root())).then(|| Place::Index(Box::new(base), &**key))
            }
            _ => None,
        }
    }
}

fn is_new_map(e: &Expr) -> bool {
    matches!(&e.kind, ExprKind::EnumVariantWithData(en, var, _) if en == "HashMap" && var == "new")
}

fn same_place(a: &Place<&Expr>, b: &Place<&Expr>) -> bool {
    match (a, b) {
        (Place::Member(x), Place::Member(y)) => x == y,
        (Place::Index(a, ka), Place::Index(b, kb)) => {
            same_place(a, b) && crate::pretty::fmt_expr(ka) == crate::pretty::fmt_expr(kb)
        }
        _ => false,
    }
}

/// Whether `e` reads the name `name`.
pub(crate) fn mentions(e: &Expr, name: &str) -> bool {
    let hit = std::cell::Cell::new(false);
    crate::codegen::solidity::core::types::subst_expr_where(e, &|x| {
        if matches!(&x.kind, ExprKind::Ident(n) if n == name) {
            hit.set(true);
        }
        None
    });
    hit.get()
}

/// Whether any value, key or condition in `ops` reads the name `name`.
pub(crate) fn ops_mention(ops: &[StorageOp<&Expr>], name: &str) -> bool {
    fn place(p: &Place<&Expr>, name: &str) -> bool {
        match p {
            Place::Member(_) => false,
            Place::Index(base, k) => place(base, name) || mentions(k, name),
        }
    }
    let mut hit = false;
    for op in ops {
        op.walk(&mut |op| {
            hit |= match op {
                StorageOp::MapInsert(p, k, v) | StorageOp::MapUpdate(p, k, v) => {
                    place(p, name) || mentions(k, name) || mentions(v, name)
                }
                StorageOp::MapRemove(p, k) | StorageOp::Entry(p, k, _) => place(p, name) || mentions(k, name),
                StorageOp::MapClear(p) => place(p, name),
                StorageOp::Alias(_, e, _) | StorageOp::Let(_, e, _) | StorageOp::If(e, ..) => mentions(e, name),
            };
        });
    }
    hit
}

/// `let _x = (m, e, ..)` with `_x` unread and `m` a storage map place
/// (`is_map`): reading a map cannot fail, so only the other items and the
/// keys on the way to `m` run. `None` when no item is a map.
pub(crate) fn discarded_map_tuple<'e>(
    p: &Pattern,
    v: &'e Expr,
    read: bool,
    mut is_map: impl FnMut(&Expr) -> bool,
) -> Option<Vec<&'e Expr>> {
    if read || !matches!(p, Pattern::Ident(_) | Pattern::Wildcard) {
        return None;
    }
    let ExprKind::Tuple(items) = &v.kind else { return None };
    let mut out = Vec::new();
    let mut dropped = false;
    for item in items {
        if is_map(item) {
            dropped = true;
            let mut keys = Vec::new();
            let mut e = item;
            while let ExprKind::Index(base, k) = &e.kind {
                keys.push(&**k);
                e = base;
            }
            out.extend(keys.into_iter().rev());
        } else {
            out.push(item);
        }
    }
    dropped.then_some(out)
}
