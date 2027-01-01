// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! EVM codegen — width-specific wrapping arithmetic (`+%` / `-%` / `*%`).
//!
//! Solidity 0.8 traps on overflow, while Cambrian's wrapping operators are
//! defined to wrap at the operand width. Each `(op, width)` pair lowers to a
//! helper whose `unchecked` body works at that width, so the wrapped value
//! is already truncated before any enclosing expression sees it. Helpers
//! are free functions emitted once at file scope, which makes them callable
//! from contracts, free `pure fn`s, and libraries alike.

use super::scratch::EmitScratch;
use crate::ast::BinOp;
use std::cell::RefCell;
use std::collections::BTreeSet;

fn wrapping_op_symbol(op: &BinOp) -> &'static str {
    match op {
        BinOp::WrappingAdd => "+",
        BinOp::WrappingSub => "-",
        BinOp::WrappingMul => "*",
        _ => unreachable!("not a wrapping binop"),
    }
}

fn wrapping_helper_basename(op: &BinOp) -> &'static str {
    match op {
        BinOp::WrappingAdd => "_wadd",
        BinOp::WrappingSub => "_wsub",
        BinOp::WrappingMul => "_wmul",
        _ => unreachable!("not a wrapping binop"),
    }
}

pub(crate) fn wrapping_helper_name(op: &BinOp, sol_ty: &str) -> String {
    let base = if sol_ty == "uint256" {
        wrapping_helper_basename(op).to_string()
    } else {
        format!("{}_{}", wrapping_helper_basename(op), sol_ty)
    };
    super::types::helper_name(&base)
}

fn wrapping_op_tag(op: &BinOp) -> u8 {
    match op {
        BinOp::WrappingAdd => 0,
        BinOp::WrappingSub => 1,
        BinOp::WrappingMul => 2,
        _ => unreachable!("not a wrapping binop"),
    }
}

fn wrapping_op_from_tag(tag: u8) -> BinOp {
    match tag {
        0 => BinOp::WrappingAdd,
        1 => BinOp::WrappingSub,
        2 => BinOp::WrappingMul,
        _ => unreachable!("invalid wrapping op tag"),
    }
}

/// Lower `l <op> r` to its width-specific helper call and record the helper
/// so the file-scope definition is emitted.
pub(crate) fn gen_wrapping_call(
    op: &BinOp,
    l: &str,
    r: &str,
    sol_ty: &str,
    scratch: &RefCell<EmitScratch>,
) -> String {
    scratch
        .borrow_mut()
        .record_wrapping_helper(wrapping_op_tag(op), sol_ty);
    format!("{}({}, {})", wrapping_helper_name(op, sol_ty), l, r)
}

/// File-scope definitions for the helpers recorded by [`gen_wrapping_call`].
pub(crate) fn gen_wrapping_helpers(used: &BTreeSet<(u8, String)>) -> String {
    let mut out = String::new();
    for (tag, sol_ty) in used {
        let op = wrapping_op_from_tag(*tag);
        out.push_str(&format!(
            "function {name}({sol_ty} a, {sol_ty} b) pure returns ({sol_ty}) {{ unchecked {{ return a {sym} b; }} }}\n",
            name = wrapping_helper_name(&op, sol_ty),
            sym = wrapping_op_symbol(&op),
        ));
    }
    if !out.is_empty() {
        out.push('\n');
    }
    out
}
