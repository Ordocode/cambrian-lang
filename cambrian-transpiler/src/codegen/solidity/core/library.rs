// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! Phase Library-3: EVM codegen for Cambrian `library` declarations.
//!
//! Cambrian:
//!     library SafeMath {
//!         pure fn add(a: u256, b: u256) -> u256 { a + b }
//!         const MAX: u256 = ...
//!         type Amount = u256
//!     }
//!
//! Solidity:
//!     library SafeMath {
//!         function add(uint256 a, uint256 b) internal pure returns (uint256) {
//!             return a + b;
//!         }
//!     }
//!
//! Free-function `pure fn`s at program scope continue to lower via
//! [`evm_pure::gen_program_pure_fns`] (inlined at every call site).
//! Library-scoped `pure fn`s lower to `internal` library functions
//! (jumped to once per call, saving bytecode for helpers used in
//! many entities). The two surfaces are intentionally separate so
//! existing fixtures keep their free-function lowering.

use super::ctx::EvmCtx;
use super::scratch::EmitScratch;
use super::types::*;
use super::pure::gen_selected;
use crate::ast::{Entity, LibraryDecl, Program, Type};
use crate::ir::checked::TypedProgram;
use std::cell::RefCell;

/// Emit `library <Name> { ... }` for every library in the program.
pub(crate) fn gen_program_libraries(
    program: &Program,
    typed: &TypedProgram,
    ctx: &EvmCtx,
    scratch: &RefCell<EmitScratch>,
) -> String {
    if program.libraries.is_empty() {
        return String::new();
    }
    let mut out = String::new();
    for lib in &program.libraries {
        out.push_str(&gen_library(lib, typed, ctx, scratch));
        out.push('\n');
    }
    out
}

fn gen_library(
    lib: &LibraryDecl,
    typed: &TypedProgram,
    ctx: &EvmCtx,
    scratch: &RefCell<EmitScratch>,
) -> String {
    let mut out = format!("library {} {{\n", lib.name);

    // type aliases first (so subsequent fns can reference them)
    for ta in &lib.type_aliases {
        out.push_str(&format!(
            "    type {} is {};\n",
            ta.name,
            user_defined_value_type_base(&ta.ty),
        ));
    }
    if !lib.type_aliases.is_empty() {
        out.push('\n');
    }

    // constants
    for c in &lib.constants {
        let val = crate::codegen::solidity::evm::entity::closed_constant(
            typed,
            crate::ir::ty::DeclarationScope::Library(lib.name.clone()),
            &c.name,
            ctx,
            scratch,
        );
        out.push_str(&format!(
            "    {} constant {} = {};\n",
            sol_type(&c.ty, false),
            c.name,
            val,
        ));
    }
    if !lib.constants.is_empty() {
        out.push('\n');
    }

    // pure fns
    for pf in &lib.pure_fns {
        out.push_str(&gen_selected(pf, Some(&lib.name), typed, ctx, scratch));
    }

    out.push_str("}\n");
    out
}

pub(crate) fn synthetic_entity(prefix: &str) -> Entity {
    Entity {
        name: format!("lib_const_{}", prefix),
        records: vec![],
        enums: vec![],
        type_aliases: vec![],
        constants: vec![],
        events: vec![],
        errors: vec![],
        macros: vec![],
        routes: vec![],
        members: vec![],
        span: crate::ast::Span::none(),
    }
}

/// Solidity user-defined value types only accept a *primitive* base.
/// For `type Foo = u256;` we emit `type Foo is uint256;`. For more
/// complex aliases we fall back to a comment placeholder; the
/// validator (V47) is responsible for surfacing unsupported aliases.
fn user_defined_value_type_base(ty: &Type) -> String {
    match ty {
        Type::Simple(_) => sol_type(ty, false),
        _ => "uint256".to_string(),
    }
}
