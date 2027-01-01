// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! EVM codegen — entity contract assembly + payload-enum helpers.

use super::route::{
    gen_cam_self_wrappers, gen_constructor_deterministic, gen_initialize_fn,
    gen_route_impl_ext, has_non_identity_init_params,
};
use crate::ast::{Entity, EnumDecl, Program, Type};
use crate::codegen::solidity::core::ctx::EvmCtx;
use crate::codegen::solidity::core::scratch::EmitScratch;
use crate::codegen::solidity::core::state::{is_payload_enum, payload_enum_field_name};
use crate::codegen::solidity::core::types::*;
use std::cell::RefCell;

// ---------------------------------------------------------------------------
// Entity contract generation
// ---------------------------------------------------------------------------

pub(super) fn gen_entity_contract(
    entity: &Entity,
    program: &Program,
    typed: &crate::ir::checked::TypedProgram,
    ctx: &EvmCtx,
    scratch: &RefCell<EmitScratch>,
) -> String {
    let mut out = String::new();
    // Behind a proxy, `_factory` and identity live in proxy storage (set by
    // `__cam_bindIdentity`), not in immutables of the shared implementation.
    let upgrade = ctx.upgrade_policy(&entity.name);
    let immutable = if upgrade.is_some() { "" } else { "immutable " };

    out.push_str(&format!("contract {} {{\n", entity.name));

    // Enums / structs in dependency order (P2 kernel graphs).
    let graphs = crate::analysis::ProgramGraphs::build(program);
    for item in graphs.resolve_entity_types(entity) {
        match item {
            crate::analysis::TypeItem::Enum(e) => {
                out.push_str(&gen_enum_decl(e, entity, ctx));
                out.push('\n');
                out.push_str(&entity_option_structs(program, ctx, &entity.name, &e.name));
            }
            crate::analysis::TypeItem::Record(rec) => {
                out.push_str(&format!("    struct {} {{\n", rec.name));
                for field in &rec.fields {
                    out.push_str(&format!(
                        "        {} {};\n",
                        sol_type_entity(entity, &field.ty, false, ctx),
                        sol_field_ident(&field.name)
                    ));
                }
                out.push_str("    }\n\n");
                out.push_str(&entity_option_structs(program, ctx, &entity.name, &rec.name));
            }
        }
    }

    // Phase EVM-P0-C: entity-scope events lower to Solidity `event`
    // declarations inside the contract.
    for ev in &entity.events {
        let names = sol_abi_param_names(ev.params.iter().map(|p| p.name.as_str()));
        let params: Vec<String> = ev
            .params
            .iter()
            .zip(names)
            .map(|(p, name)| {
                let ty = sol_type_entity(entity, &p.ty, false, ctx);
                if p.indexed {
                    format!("{ty} indexed {name}")
                } else {
                    format!("{ty} {name}")
                }
            })
            .collect();
        out.push_str(&format!("    event {}({});\n", ev.name, params.join(", ")));
    }
    if !entity.events.is_empty() {
        out.push('\n');
    }

    // Phase EVM-P0-D: entity-scope errors lower to Solidity `error`
    // declarations inside the contract.
    for er in &entity.errors {
        let names = sol_abi_param_names(er.params.iter().map(|p| p.name.as_str()));
        let params: Vec<String> = er
            .params
            .iter()
            .zip(names)
            .map(|(p, name)| {
                let ty = sol_type_entity(entity, &p.ty, false, ctx);
                format!("{ty} {name}")
            })
            .collect();
        out.push_str(&format!("    error {}({});\n", er.name, params.join(", ")));
    }
    if !entity.errors.is_empty() {
        out.push('\n');
    }

    // Constants — render with declared type (address consts need explicit wrap).
    for c in &entity.constants {
        let ty = sol_type_entity(entity, &c.ty, false, ctx);
        let val = closed_constant(
            typed,
            crate::ir::ty::DeclarationScope::Entity(entity.name.clone()),
            &c.name,
            ctx,
            scratch,
        );
        out.push_str(&format!("    {} public constant {} = {};\n", ty, c.name, val));
    }
    if !entity.constants.is_empty() {
        out.push('\n');
    }

    // In deterministic mode, emit _factory immutable before other members
    if ctx.is_deterministic_mode() {
        out.push_str(&format!("    address public {immutable}_factory;\n"));
    }

    // Members (identity → immutable, mappings → storage only, others → public)
    for member in &entity.members {
        if member.is_identity {
            let id_ty = sol_type_entity(entity, &member.ty, false, ctx);
            if id_ty.starts_with("string") || id_ty.contains("[]") {
                out.push_str(&format!("    {} public {};\n", id_ty, member.name));
            } else {
                out.push_str(&format!(
                    "    {} public {}{};\n",
                    id_ty,
                    immutable,
                    member.name
                ));
            }
        } else if is_mapping_type(&member.ty) {
            out.push_str(&format!(
                "    {} public {};\n",
                sol_type_entity(entity, &member.ty, false, ctx),
                member.name
            ));
            // EVM-13: when the HashMap is iterated anywhere in the entity
            // (`.keys()` / `.values()` / `.iter()`), emit the parallel
            // key-index array + reverse-index lookup, and force the
            // existence-flag mapping (used to detect first-time inserts
            // for the push step). When the map is *not* iterated, only
            // emit `_exists` if explicit `.exists()` calls require it
            // (preserves the prior gas-cheap layout for non-iterated
            // maps).
            let iterated = ctx.hashmap_member_is_iterated(entity, &member.name);
            // Read the decision from the program context rather than
            // recomputing it: the insert/update and remove lowering in
            // `transform` read the same entry, so a sidecar can never be
            // declared and read without also being written.
            let needs_exists = ctx.member_has_exists_sidecar(&entity.name, &member.name);
            if let Type::Generic(_, params) = &member.ty {
                if params.len() >= 1 {
                    let key_ty = sol_type(&params[0], false);
                    if needs_exists {
                        out.push_str(&format!(
                            "    mapping({} => bool) public {}_exists;\n",
                            key_ty, member.name
                        ));
                    }
                    // EVM-3 Batch G2: 2-level sidecar for nested
                    // HashMap members whose inner mapping is queried
                    // via `.exists()` (directly or through a
                    // let-bound alias). Only emitted for mappings
                    // shaped `HashMap<K1, HashMap<K2, V>>`.
                    if params.len() == 2
                        && is_mapping_type(&params[1])
                        && ctx.member_has_inner_exists(entity, &member.name)
                    {
                        if let Type::Generic(_, inner_params) = &params[1] {
                            if inner_params.len() == 2 {
                                let inner_key_ty = sol_type(&inner_params[0], false);
                                out.push_str(&format!(
                                    "    mapping({} => mapping({} => bool)) public {}_inner_exists;\n",
                                    key_ty, inner_key_ty, member.name
                                ));
                            }
                        }
                    }
                    if iterated {
                        // Public getter on the key array gives users a
                        // cheap on-chain reader (auto-generated by
                        // Solidity for `T[] public`). The reverse-index
                        // mapping stays private — it's an
                        // implementation detail of swap-pop removal.
                        out.push_str(&format!("    {}[] public {}_keys;\n", key_ty, member.name));
                        out.push_str(&format!(
                            "    mapping({} => uint256) private {}_keys_index;\n",
                            key_ty, member.name
                        ));
                    }
                }
            }
        } else if type_contains_array_storage(entity, &member.ty, ctx) {
            out.push_str(&format!(
                "    {} {};\n",
                sol_type_entity(entity, &member.ty, false, ctx),
                member.name
            ));
            // A dynamic array is internal, so a generated test cannot call
            // `sut.m_proposals().length`. Public arrays also only expose an
            // index getter, not `.length`, so emit an explicit length view.
            if matches!(&member.ty, Type::Generic(name, _) if name == "Vec") {
                out.push_str(&format!(
                    "    function {name}Length() public view returns (uint256) {{ return {name}.length; }}\n",
                    name = member.name
                ));
            }
        } else {
            out.push_str(&format!(
                "    {} public {};\n",
                sol_type_entity(entity, &member.ty, false, ctx),
                member.name
            ));
        }
    }

    // _initialized flag only needed when we'll emit initialize()
    let needs_initialize =
        upgrade.is_some() || (ctx.is_deterministic_mode() && has_non_identity_init_params(entity));
    if needs_initialize {
        out.push_str("    bool private _initialized;\n");
        if upgrade.is_none() && ctx.allow_constructor_payable && super::route::init_reads_value(entity) {
            out.push_str(&format!("    uint256 private immutable {};\n", super::route::CONSTRUCTOR_VALUE));
        }
    }

    if ctx.is_deterministic_mode() || !entity.members.is_empty() {
        out.push('\n');
    }

    // Constructor
    match upgrade {
        Some(_) => out.push_str(&super::upgrade::gen_implementation_constructor(entity, ctx)),
        None => out.push_str(&gen_constructor_deterministic(entity, program, typed, ctx, scratch)),
    }
    out.push('\n');

    // Initialize function (deterministic mode only, when needed); the
    // bootstrap of an upgradeable entity.
    if needs_initialize {
        out.push_str(&gen_initialize_fn(entity, program, typed, ctx, scratch));
        out.push('\n');
    }
    if let Some(policy) = upgrade {
        out.push_str(&super::upgrade::gen_support(entity, program, ctx, policy));
    }


    // Routes
    for route in &entity.routes {
        let body = gen_route_impl_ext(entity, route, program, typed, ctx, scratch);
        if !body.is_empty() {
            out.push_str(&body);
            out.push('\n');
        }
    }

    out.push_str(&gen_cam_self_wrappers(entity, program, ctx));

    // `@macro` calls the route printer outlined (before a commit).
    for f in scratch.borrow_mut().take_macro_fns(&entity.name) {
        out.push('\n');
        out.push_str(&f);
    }

    out.push_str(&crate::codegen::solidity::core::equality::gen_eq_helpers(
        program,
        Some(entity),
        ctx,
        scratch,
    ));

    out.push_str("}\n");
    out
}

pub(super) fn gen_enum_decl(e: &EnumDecl, entity: &Entity, ctx: &EvmCtx) -> String {
    if is_payload_enum(e) {
        return gen_payload_enum_struct(e, entity, ctx, "    ");
    }
    let variants: Vec<&str> = e.variants.iter().map(|v| v.name.as_str()).collect();
    format!("    enum {} {{ {} }}\n", e.name, variants.join(", "))
}

/// Phase EVM-4 J1: emit a Solidity tagged union for a Cambrian enum
/// with payload variants:
///
///   enum <N>_Tag { v1, v2, ... }
///   struct <N> {
///       <N>_Tag tag;
///       <ty> v1_0;
///       <ty> v2_0;
///       <ty> v2_1;
///       ...
///   }
///
/// `indent` is the leading whitespace (4 spaces inside a contract,
/// empty at file scope); payload types are named as `scope` sees them.
pub(super) fn gen_payload_enum_struct(e: &EnumDecl, scope: &Entity, ctx: &EvmCtx, indent: &str) -> String {
    let tag_name = format!("{}_Tag", e.name);
    let variant_names: Vec<&str> = e.variants.iter().map(|v| v.name.as_str()).collect();
    let mut out = String::new();
    out.push_str(&format!(
        "{}enum {} {{ {} }}\n",
        indent,
        tag_name,
        variant_names.join(", ")
    ));
    out.push_str(&format!("{}struct {} {{\n", indent, e.name));
    out.push_str(&format!("{}    {} tag;\n", indent, tag_name));
    for v in &e.variants {
        for (i, fty) in v.fields.iter().enumerate() {
            let fname = payload_enum_field_name(e, &v.name, i);
            out.push_str(&format!(
                "{}    {} {};\n",
                indent,
                sol_type_entity(scope, fty, false, ctx),
                fname
            ));
        }
    }
    out.push_str(&format!("{}}}\n", indent));
    out
}

/// A constant's value from the checked IR (P11b-6f); a Solidity constant is a
/// single expression, so it needs no statements.
pub(crate) fn closed_constant(
    typed: &crate::ir::checked::TypedProgram,
    owner: crate::ir::ty::DeclarationScope,
    name: &str,
    ctx: &EvmCtx,
    scratch: &RefCell<EmitScratch>,
) -> String {
    let c = typed
        .constants
        .iter()
        .find(|c| c.owner == owner && c.name == name)
        .unwrap_or_else(|| panic!("constant `{owner:?}::{name}` is not checked"));
    let (lines, value) = crate::codegen::solidity::core::checked::print_closed_expr(
        &c.value,
        &[],
        &typed.total_fns,
        None,
        ctx,
        scratch,
    );
    assert!(lines.is_empty(), "constant `{name}` needs statements");
    value
}

/// `Option` carriers whose payload is this entity's own record or enum: they
/// name the type as the contract sees it, so they are declared inside it (and
/// hide a file-level carrier of the same name, as the type hides its own).
fn entity_option_structs(program: &crate::ast::Program, ctx: &EvmCtx, entity: &str, type_name: &str) -> String {
    crate::codegen::solidity::core::option::gen_entity_option_structs_for_named(program, ctx, entity, type_name)
        .lines()
        .map(|l| if l.is_empty() { "\n".to_string() } else { format!("    {l}\n") })
        .collect()
}
