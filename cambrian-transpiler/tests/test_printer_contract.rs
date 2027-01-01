// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! Printer contract (target architecture §7, P11b-6): the route and
//! declaration printers that moved to the checked IR read expressions and
//! actions only from it. They name no expression / action AST type and call
//! no legacy expression printer. Declarations (`Entity`, `Route`, `Param`,
//! `Member`) stay AST: they carry no expressions the printers read.
//!
//! Not listed yet: the Lean member-transform module (`lean/member.rs`) and
//! the route-local helpers (`lean/core/route_local.rs`), which still print
//! transforms through the legacy Lean expression printer.

use std::fs;
use std::path::Path;

const PRINTERS: &[&str] = &[
    "src/codegen/solidity/evm/route.rs",
    "src/codegen/solidity/evm/entity.rs",
    "src/codegen/solidity/core/checked.rs",
    "src/codegen/lean/route.rs",
    "src/codegen/lean/checked/mod.rs",
    "src/codegen/lean/checked/expr.rs",
    "src/codegen/lean/checked/route.rs",
];

const FORBIDDEN: &[&str] = &[
    // Expression / action AST.
    "Expr",
    "ExprKind",
    "RouteAction",
    "Pattern",
    // The legacy typed-expression IR.
    "TypedExpr",
    "TypedExprKind",
    // Legacy expression printers and their type inference.
    "gen_expr",
    "gen_expr_hoisted",
    "gen_expr_as_type",
    "gen_expr_as_route_result",
    "infer_let_type_entity",
    "actual_sol_type",
];

fn is_ident_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

/// Whole-identifier occurrences of `word` in `line`.
fn mentions(line: &str, word: &str) -> bool {
    let bytes = line.as_bytes();
    line.match_indices(word).any(|(i, _)| {
        let before = i == 0 || !is_ident_byte(bytes[i - 1]);
        let end = i + word.len();
        let after = end >= bytes.len() || !is_ident_byte(bytes[end]);
        before && after
    })
}

#[test]
fn migrated_printers_read_only_the_checked_ir() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut violations = Vec::new();
    for rel in PRINTERS {
        let src = fs::read_to_string(root.join(rel)).unwrap_or_else(|e| panic!("read {rel}: {e}"));
        for (n, line) in src.lines().enumerate() {
            let code = line.split("//").next().unwrap_or("");
            for word in FORBIDDEN {
                if mentions(code, word) {
                    violations.push(format!("{rel}:{}: `{word}`: {}", n + 1, line.trim()));
                }
            }
        }
    }
    assert!(violations.is_empty(), "printer contract violations:\n{}", violations.join("\n"));
}

#[test]
fn the_contract_check_sees_a_violation() {
    assert!(mentions("use crate::ast::{Entity, Expr};", "Expr"));
    assert!(!mentions("fn f(e: &TExpr) -> TExprKind", "Expr"));
    assert!(!mentions("let x = gen_expr_hoisted(a);", "gen_expr"));
}
