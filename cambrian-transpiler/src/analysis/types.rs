// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! Type-reference graph and declaration ordering.
//!
//! Lean has no forward references for `structure` / `inductive` (outside a
//! `mutual` block); EVM benefits from the same dependency order even though
//! Solidity tolerates forward references.

use std::collections::{HashMap, HashSet};

use crate::ast::{EnumDecl, Record, Type, TypeAlias};
use crate::graph;

/// One user-defined type declaration (record or enum) for dependency ordering.
pub enum TypeItem<'a> {
    Record(&'a Record),
    Enum(&'a EnumDecl),
}

impl<'a> TypeItem<'a> {
    pub fn name(&self) -> &'a str {
        match self {
            TypeItem::Record(r) => &r.name,
            TypeItem::Enum(e) => &e.name,
        }
    }

    /// Base type names in this item's field / variant-payload types.
    fn referenced_names(&self) -> HashSet<String> {
        let mut acc = HashSet::new();
        match self {
            TypeItem::Record(r) => {
                for f in &r.fields {
                    collect_type_names(&f.ty, &mut acc);
                }
            }
            TypeItem::Enum(e) => {
                for v in &e.variants {
                    for t in &v.fields {
                        collect_type_names(t, &mut acc);
                    }
                }
            }
        }
        acc
    }
}

/// Collect every base type name mentioned in `ty` (recursing through
/// generics / tuples / typed-addresses).
pub(crate) fn collect_type_names(ty: &Type, into: &mut HashSet<String>) {
    match ty {
        Type::Simple(n) | Type::TypedAddress(n) => {
            into.insert(n.clone());
        }
        Type::Generic(n, params) => {
            into.insert(n.clone());
            for p in params {
                collect_type_names(p, into);
            }
        }
        Type::Tuple(parts) => {
            for p in parts {
                collect_type_names(p, into);
            }
        }
    }
}

/// Topologically order `records` + `enums` so every type is emitted
/// after the sibling types it references. Cycles fall back to declaration
/// order on the back-edge (`dfs_topo` skips already-visited nodes).
///
/// Only direct references count; see [`order_type_items_through_aliases`].
pub fn order_type_items<'a>(
    records: &'a [Record],
    enums: &'a [EnumDecl],
) -> Vec<TypeItem<'a>> {
    let items = records
        .iter()
        .map(TypeItem::Record)
        .chain(enums.iter().map(TypeItem::Enum))
        .collect();
    topo_order(items, TypeItem::referenced_names)
}

/// [`order_type_items`] for the default Lean profile, whose type lowering
/// inlines aliases: a reference to an alias is a reference to its target.
///
/// `aliases` are those of the scope that declares the items; `outer_aliases`
/// are the program's when that scope is an entity. Names resolve as in Lean's
/// `resolve_user_type`: scope alias, outer alias, then sibling type. An outer
/// alias resolves at program scope, so it never names a sibling.
///
/// Re-sorts the direct order, so an order that already declares every type
/// before its uses comes back unchanged.
pub fn order_type_items_through_aliases<'a>(
    records: &'a [Record],
    enums: &'a [EnumDecl],
    aliases: &[TypeAlias],
    outer_aliases: &[TypeAlias],
) -> Vec<TypeItem<'a>> {
    topo_order(order_type_items(records, enums), |item| {
        let mut pending: Vec<String> = item.referenced_names().into_iter().collect();
        let mut expanded: HashSet<String> = HashSet::new();
        let mut siblings = HashSet::new();
        while let Some(name) = pending.pop() {
            if let Some(alias) = aliases.iter().find(|a| a.name == name) {
                if expanded.insert(name) {
                    let mut target = HashSet::new();
                    collect_type_names(&alias.ty, &mut target);
                    pending.extend(target);
                }
            } else if !outer_aliases.iter().any(|a| a.name == name) {
                siblings.insert(name);
            }
        }
        siblings
    })
}

/// Order `items` so each follows the items `names_of` says it references.
/// Names outside `items` are ignored.
fn topo_order<'a>(
    items: Vec<TypeItem<'a>>,
    names_of: impl Fn(&TypeItem<'a>) -> HashSet<String>,
) -> Vec<TypeItem<'a>> {
    let by_name: HashMap<&str, usize> =
        items.iter().enumerate().map(|(i, it)| (it.name(), i)).collect();
    let deps_of = |idx: usize| -> Vec<usize> {
        // Sort so the topological visit order is deterministic: HashSet
        // iteration order varies per process (SipHash seed).
        let mut names: Vec<String> = names_of(&items[idx])
            .into_iter()
            .filter(|n| n != items[idx].name())
            .collect();
        names.sort();
        names.iter().filter_map(|n| by_name.get(n.as_str()).copied()).collect()
    };
    let ordered = graph::dfs_topo(items.len(), deps_of);
    let mut src: Vec<Option<TypeItem<'a>>> = items.into_iter().map(Some).collect();
    ordered
        .into_iter()
        .map(|idx| src[idx].take().expect("each index visited once"))
        .collect()
}
