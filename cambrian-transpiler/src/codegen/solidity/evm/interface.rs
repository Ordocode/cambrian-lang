// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! EVM codegen — Solidity interface emission for typed targets.

use super::route::gen_params_entity;
use crate::ast::{Entity, ExternEntity, Type};
use crate::codegen::solidity::core::types::*;
use crate::analysis::{route_accepts_native_value, route_infer_evm_view};

// ---------------------------------------------------------------------------
// Interface declarations (Phase EVM-6)
// ---------------------------------------------------------------------------

pub(super) fn gen_interface_decl(
    target_name: &str,
    target_entity: &Entity,
    ctx: &crate::codegen::solidity::core::ctx::EvmCtx,
) -> String {
    let mut out = format!("interface I{} {{\n", target_name);
    for route in &target_entity.routes {
        if route.is_init
            || route.name == "constructor"
            || route.is_private
            || route.recover_tag.is_some()
        {
            continue;
        }
        let visibility_suffix = if route.is_pure {
            " pure"
        } else if route.is_view || route_infer_evm_view(target_entity, route) {
            " view"
        } else if route_accepts_native_value(route, target_entity) {
            " payable"
        } else {
            ""
        };
        let ret = match &route.return_type {
            Some(ty) => format!(
                " returns ({})",
                qualify_entity_types(target_entity, &sol_return_type(target_entity, ty, ctx))
            ),
            None => String::new(),
        };
        out.push_str(&format!(
            "    function {}({}) external{}{};\n",
            sol_sanitize_ident(&route.name),
            qualify_entity_types(target_entity, &gen_params_entity(target_entity, &route.params, ctx)),
            visibility_suffix,
            ret
        ));
    }
    out.push_str("}\n");
    out
}

/// The interface sits at file scope, outside the entity's contract, so the
/// entity's own records and enums are named through it (`Bridge.Answer`).
fn qualify_entity_types(entity: &Entity, sol: &str) -> String {
    let names: Vec<&str> = entity
        .records
        .iter()
        .map(|r| r.name.as_str())
        .chain(entity.enums.iter().map(|e| e.name.as_str()))
        .collect();
    if names.is_empty() {
        return sol.to_string();
    }
    let pattern = format!(r"(^|[^.\w])({})\b", names.join("|"));
    let re = regex::Regex::new(&pattern).expect("record names are identifiers");
    re.replace_all(sol, |c: &regex::Captures| format!("{}{}.{}", &c[1], entity.name, &c[2]))
        .into_owned()
}

/// Phase EVM-6 M1: emit a Solidity `interface I<Name> { ... }` from a
/// user-declared `extern entity Name { route ... ; }` block. Mirrors
/// `gen_interface_decl` but reads from `ExternRoute` instead of full
/// `Route` declarations.
pub(super) fn gen_extern_interface_decl(ext: &ExternEntity, ctx: &crate::codegen::solidity::EvmCtx) -> String {
    // Program records and enums keep their Solidity names (`sol_type` alone
    // erases a record to `uint256`).
    let scope = crate::codegen::solidity::core::library::synthetic_entity("program");
    let ty = |t: &Type| sol_type_entity(&scope, t, true, ctx);
    let mut out = format!("interface I{} {{\n", ext.name);
    for route in &ext.routes {
        let visibility_suffix = if route.is_view {
            " view"
        } else if route.is_payable {
            " payable"
        } else {
            ""
        };
        let names = crate::codegen::solidity::core::checked::distinct_names(
            &[],
            route.params.iter().map(|p| sol_sanitize_ident(&p.name)),
        );
        let params = route
            .params
            .iter()
            .zip(names)
            .map(|(p, name)| format!("{} {}", ty(&p.ty), name))
            .collect::<Vec<_>>()
            .join(", ");
        let ret = match &route.return_type {
            Some(ty_ref) => {
                let rendered = match ty_ref {
                    Type::Tuple(items) => items.iter().map(ty).collect::<Vec<_>>().join(", "),
                    other => ty(other),
                };
                format!(" returns ({})", rendered)
            }
            None => String::new(),
        };
        out.push_str(&format!(
            "    function {}({}) external{}{};\n",
            sol_sanitize_ident(&route.name),
            params,
            visibility_suffix,
            ret
        ));
    }
    out.push_str("}\n");
    out
}
