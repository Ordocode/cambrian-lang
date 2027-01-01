// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! EVM codegen — payload-enum helpers (no thread-local state).

use super::types::{zero_value, Naming};

use crate::ast::{Entity, EnumDecl};

use super::ctx::EvmCtx;

/// Phase EVM-4 J1: any variant carries fields → tagged union. Unit-only
/// enums keep the simple `enum X { ... }` Solidity form.
pub(crate) fn is_payload_enum(decl: &EnumDecl) -> bool {
    decl.variants.iter().any(|v| !v.fields.is_empty())
}

/// Phase EVM-4 J1: deterministic field name for payload-variant
/// position `idx` of `variant` in `decl`: the lowercased variant name
/// (`Deposit(u64)` -> `deposit_0`, `Withdraw(u64, String)` -> `withdraw_0`,
/// `withdraw_1`), or the exact variant name when another variant of `decl`
/// lowercases to the same word (`Foo` -> `Foo_0` next to `foo` -> `foo_0`).
pub(crate) fn payload_enum_field_name(decl: &EnumDecl, variant: &str, idx: usize) -> String {
    let lower = variant.to_lowercase();
    let shared = decl.variants.iter().filter(|v| v.name.to_lowercase() == lower).count() > 1;
    if shared && variant != lower {
        format!("{variant}_{idx}")
    } else {
        format!("{lower}_{idx}")
    }
}

/// Phase EVM-4 J1/J2: build an `<Enum>({tag: ..., field_a: ..., ...})`
/// Solidity struct-literal expression. `active` selects which variant
/// of the enum is being constructed — its payload positions get the
/// matching `value_for_active(idx) -> Option<String>` value, every
/// other variant's payload field is zero-initialised via
/// `zero_value`. `scope` declares `decl`.
pub(crate) fn payload_enum_construct<F>(
    scope: &Entity,
    decl: &EnumDecl,
    active: &str,
    ctx: &EvmCtx,
    names: Naming,
    value_for_active: F,
) -> String
where
    F: FnMut(usize) -> Option<String>,
{
    let mut value_for_active = value_for_active;
    let name = names.spell(scope, ctx, decl.name.clone());
    let mut fields = vec![format!("tag: {name}_Tag.{active}")];
    for variant in &decl.variants {
        for (idx, field_ty) in variant.fields.iter().enumerate() {
            let fname = payload_enum_field_name(decl, &variant.name, idx);
            let val = if variant.name == active {
                value_for_active(idx)
                    .unwrap_or_else(|| zero_value(scope, field_ty, ctx, names))
            } else {
                zero_value(scope, field_ty, ctx, names)
            };
            fields.push(format!("{}: {}", fname, val));
        }
    }
    format!("{name}({{{}}})", fields.join(", "))
}

/// Zero-initialise every payload field of `decl` (tag set to first variant).
pub(crate) fn payload_enum_zero_literal(scope: &Entity, decl: &EnumDecl, ctx: &EvmCtx, names: Naming) -> String {
    let tag = decl
        .variants
        .first()
        .map(|v| v.name.as_str())
        .unwrap_or("None");
    payload_enum_construct(scope, decl, tag, ctx, names, |_| None)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn payload_fields_of_case_only_variants_stay_distinct() {
        let program = crate::ProgramParser::new()
            .parse("enum Payload { Foo(u64), foo(u64), Deposit(u64, u64), Rec }")
            .expect("parses");
        let decl = &program.enums[0];
        assert_eq!(payload_enum_field_name(decl, "Foo", 0), "Foo_0");
        assert_eq!(payload_enum_field_name(decl, "foo", 0), "foo_0");
        assert_eq!(payload_enum_field_name(decl, "Deposit", 1), "deposit_1");
    }
}
