// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! EVM/Solidity adapter — entities, routes, factory.
//!
//! ## CEI ordering (adapter policy)
//!
//! Route bodies follow **Checks → Effects → Interactions**:
//! 1. **Checks** — route-level / per-phase `where` clauses and `from` sender verification
//! 2. **Effects** — member transforms / SSTORE (`gen_member_updates*`)
//! 3. **Interactions** — sends, deploys, external calls (`gen_action*`)
//!
//! Unphased routes emit checks, then all member updates, then all actions.
//! Phased routes repeat (checks → updates → actions) per phase.

pub mod analysis;
pub mod entity;
pub mod expr;
pub mod factory;
pub mod foreign_const;
pub mod interface;
pub mod route;
pub mod typed_addr;
pub mod upgrade;

use crate::ast::{Program, Type};
use std::cell::RefCell;

use crate::codegen::solidity::core::ctx::EvmCtx;
use crate::codegen::solidity::core::scratch::EmitScratch;
use crate::codegen::solidity::core::option::{
    gen_option_structs_for_named, gen_option_structs_primitive,
};
use crate::codegen::solidity::core::state::is_payload_enum;
use crate::codegen::solidity::core::types::{
    gen_checked_downcast_helpers, sol_abi_param_names, sol_field_ident, sol_type_entity,
};


use crate::codegen::solidity::core::library::gen_program_libraries;
use crate::codegen::solidity::core::pure::{gen_program_pure_fns, gen_stdlib_helpers};
use typed_addr::collect_typed_addr_refs_from_action;
use entity::{gen_entity_contract, gen_payload_enum_struct};
use factory::{gen_factory_contract, gen_factory_interface};
use interface::{gen_extern_interface_decl, gen_interface_decl};

pub fn gen_evm_solidity(program: &Program, deterministic: bool) -> String {
    gen_evm_solidity_opts(program, deterministic, true)
}

pub fn gen_evm_solidity_opts(
    program: &Program,
    deterministic: bool,
    allow_constructor_payable: bool,
) -> String {
    gen_evm_solidity_project(program, deterministic, allow_constructor_payable, &Default::default())
}

/// The project's Solidity, with its upgradeable entities behind proxies.
pub fn gen_evm_solidity_project(
    program: &Program,
    deterministic: bool,
    allow_constructor_payable: bool,
    upgrades: &crate::project::UpgradePlan,
) -> String {
    // Only the legacy route printer had a non-deterministic constructor and
    // body path (P11b-6d); F6 already refuses `deterministic_addresses: false`.
    assert!(
        deterministic,
        "EVM emission is deterministic only (CREATE2 factory, F6)"
    );
    let expanded = crate::codegen::solidity::core::alias::expand_type_aliases(program);
    let program: &Program = &expanded;
    let _names = crate::codegen::solidity::core::types::FileScopeNames::install(program);
    let mut ctx = EvmCtx::build(program, deterministic, allow_constructor_payable);
    ctx.upgrades = upgrades.clone();
    let typed = crate::ir::checked::check_program(program, crate::target::Domain::Evm);
    let specs = crate::ir::checked::check_specs(program, crate::target::Domain::Evm);
    ctx.checked_options = crate::codegen::solidity::core::option::CheckedOptions::collect(&typed, &specs);
    let scratch = RefCell::new(EmitScratch::new());
    let mut out = String::new();
    // Generated Solidity is the user's. UNLICENSED = no extra license from
    // the compiler (see README / docs/STDLIB.md).
    out.push_str("// SPDX-License-Identifier: UNLICENSED\n");
    out.push_str("pragma solidity ^0.8.24;\n\n");

    let mut sol_imports: Vec<&str> = program
        .extern_entities
        .iter()
        .filter_map(|e| e.solidity_import.as_deref())
        .collect();
    sol_imports.sort();
    sol_imports.dedup();
    if !sol_imports.is_empty() {
        for path in &sol_imports {
            out.push_str(&format!("import \"{}\";\n", path));
        }
        out.push('\n');
    }

    let defined_entity_names: Vec<&str> =
        program.entities.iter().map(|e| e.name.as_str()).collect();

    let mut ext_interfaces: Vec<String> = vec![];
    let mut int_interfaces: Vec<String> = vec![];

    let push_iface =
        |en: &String, defined: &[&str], ext: &mut Vec<String>, int: &mut Vec<String>| {
            if defined.contains(&en.as_str()) {
                if !int.contains(en) {
                    int.push(en.clone());
                }
            } else if !ext.contains(en) {
                ext.push(en.clone());
            }
        };

    // `x as Address<I>` (C37) calls through `I`'s interface.
    let mut cast_targets = Vec::new();
    crate::ast::map_program_exprs(&mut program.clone(), |e| {
        if let crate::ast::ExprKind::Cast(_, Type::TypedAddress(en)) = &e.kind {
            cast_targets.push(en.clone());
        }
    });
    for en in &cast_targets {
        push_iface(en, &defined_entity_names, &mut ext_interfaces, &mut int_interfaces);
    }

    for entity in &program.entities {
        for route in &entity.routes {
            for param in &route.params {
                for en in typed_addresses_in(&param.ty) {
                    push_iface(
                        &en,
                        &defined_entity_names,
                        &mut ext_interfaces,
                        &mut int_interfaces,
                    );
                }
            }
            let actions = route.body.all_actions();
            for action in actions {
                collect_typed_addr_refs_from_action(
                    action,
                    entity,
                    route,
                    &defined_entity_names,
                    &mut ext_interfaces,
                    &mut int_interfaces,
                );
            }
        }
        for member in &entity.members {
            for en in typed_addresses_in(&member.ty) {
                push_iface(
                    &en,
                    &defined_entity_names,
                    &mut ext_interfaces,
                    &mut int_interfaces,
                );
            }
        }
    }

    if deterministic {
        out.push_str(&gen_factory_interface(program, &ctx, &scratch));
        out.push('\n');
        out.push_str(&upgrade::gen_header(&ctx));
    }

    for iface_name in &ext_interfaces {
        if let Some(ext) = program
            .extern_entities
            .iter()
            .find(|e| e.name == *iface_name)
        {
            if ext.solidity_import.is_some() {
                continue;
            }
            out.push_str(&gen_extern_interface_decl(ext, &ctx));
            out.push('\n');
        } else {
            debug_assert!(
                false,
                "EVM-6 M1: typed send to undeclared external entity '{}' should have been rejected by validator E22",
                iface_name,
            );
            out.push_str(&format!(
                "interface I{} {{\n    // EVM-6 M1: external entity '{}' is not declared via `extern entity {} {{ ... }}`; this stub will not compile\n}}\n\n",
                iface_name, iface_name, iface_name
            ));
        }
    }

    for iface_name in &int_interfaces {
        if let Some(target_entity) = program.entities.iter().find(|e| e.name == *iface_name) {
            out.push_str(&gen_interface_decl(iface_name, target_entity, &ctx));
            out.push('\n');
        }
    }

    out.push_str(&gen_option_structs_primitive(program, &ctx));

    let graphs = crate::analysis::ProgramGraphs::build(program);
    let program_scope = crate::codegen::solidity::core::library::synthetic_entity("program");
    for item in graphs.resolve_program_types(program) {
        match item {
            crate::analysis::TypeItem::Record(rec) => {
                out.push_str(&format!("struct {} {{\n", rec.name));
                for field in &rec.fields {
                    out.push_str(&format!(
                        "    {} {};\n",
                        sol_type_entity(&program_scope, &field.ty, false, &ctx),
                        sol_field_ident(&field.name)
                    ));
                }
                out.push_str("}\n\n");
                out.push_str(&gen_option_structs_for_named(program, &ctx, &rec.name));
            }
            crate::analysis::TypeItem::Enum(e) => {
                if is_payload_enum(e) {
                    out.push_str(&gen_payload_enum_struct(e, &program_scope, &ctx, ""));
                    out.push('\n');
                } else {
                    let variants: Vec<&str> = e.variants.iter().map(|v| v.name.as_str()).collect();
                    out.push_str(&format!(
                        "enum {} {{ {} }}\n\n",
                        e.name,
                        variants.join(", ")
                    ));
                }
                out.push_str(&gen_option_structs_for_named(program, &ctx, &e.name));
            }
        }
    }

    for ev in &program.events {
        let names = sol_abi_param_names(ev.params.iter().map(|p| p.name.as_str()));
        let params: Vec<String> = ev
            .params
            .iter()
            .zip(names)
            .map(|(p, name)| {
                let ty = sol_type_entity(&program_scope, &p.ty, false, &ctx);
                if p.indexed {
                    format!("{ty} indexed {name}")
                } else {
                    format!("{ty} {name}")
                }
            })
            .collect();
        out.push_str(&format!("event {}({});\n", ev.name, params.join(", ")));
    }
    if !program.events.is_empty() {
        out.push('\n');
    }

    for er in &program.errors {
        let names = sol_abi_param_names(er.params.iter().map(|p| p.name.as_str()));
        let params: Vec<String> = er
            .params
            .iter()
            .zip(names)
            .map(|(p, name)| {
                let ty = sol_type_entity(&program_scope, &p.ty, false, &ctx);
                format!("{ty} {name}")
            })
            .collect();
        out.push_str(&format!("error {}({});\n", er.name, params.join(", ")));
    }
    if !program.errors.is_empty() {
        out.push('\n');
    }

    out.push_str(&gen_stdlib_helpers(program));
    out.push_str(&gen_checked_downcast_helpers());
    let mut body = String::new();
    let foreign_const_refs = foreign_const::collect_program_foreign_const_refs(program, &ctx);
    foreign_const::emit_foreign_const_libraries(
        program,
        &typed,
        &foreign_const_refs,
        &ctx,
        &scratch,
        &mut body,
    );
    body.push_str(&gen_program_libraries(program, &typed, &ctx, &scratch));
    body.push_str(&gen_program_pure_fns(program, &typed, &ctx, &scratch));
    for entity in &program.entities {
        body.push_str(&gen_entity_contract(entity, program, &typed, &ctx, &scratch));
        body.push('\n');
        if ctx.upgrade_policy(&entity.name).is_some() {
            body.push_str(&upgrade::gen_proxy(entity, &ctx));
        }
    }
    out.push_str(&crate::codegen::solidity::core::equality::gen_eq_helpers(
        program, None, &ctx, &scratch,
    ));
    let wrapping = scratch.borrow_mut().take_wrapping_helpers();
    out.push_str(&crate::codegen::solidity::core::wrapping::gen_wrapping_helpers(&wrapping));
    out.push_str(&body);

    if deterministic {
        out.push_str(&gen_factory_contract(program, &ctx, &scratch));
        out.push('\n');
    }

    out
}

/// The entities of every `Address<E>` in `ty`, nested in `Vec`, `HashMap`,
/// `Option` or a tuple too: a send to an element calls through `E`'s
/// interface.
fn typed_addresses_in(ty: &Type) -> Vec<String> {
    match ty {
        Type::TypedAddress(e) => vec![e.clone()],
        Type::Generic(n, ps) if n == "Address" => match ps.as_slice() {
            [Type::Simple(e)] => vec![e.clone()],
            _ => Vec::new(),
        },
        Type::Generic(_, ps) | Type::Tuple(ps) => ps.iter().flat_map(typed_addresses_in).collect(),
        _ => Vec::new(),
    }
}
