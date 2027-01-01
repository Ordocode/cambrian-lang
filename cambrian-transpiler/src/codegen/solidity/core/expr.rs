// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! Solidity core — small expression helpers shared by the checked printers
//! (operator spelling, `msg::` / `sys::` fields, string literals) and the test
//! call context of the Foundry harness. Expressions themselves print from the
//! checked IR (`core/checked.rs`).

use crate::ast::BinOp;


pub(crate) fn binop_str(op: &BinOp) -> &'static str {
    match op {
        BinOp::Add => "+",
        BinOp::Sub => "-",
        BinOp::Mul => "*",
        BinOp::WrappingAdd => "+",
        BinOp::WrappingSub => "-",
        BinOp::WrappingMul => "*",
        BinOp::Div => "/",
        BinOp::Mod => "%",
        BinOp::BitAnd => "&",
        BinOp::BitOr => "|",
        BinOp::BitXor => "^",
        BinOp::Shl => "<<",
        BinOp::Shr => ">>",
        BinOp::Eq => "==",
        BinOp::Ne => "!=",
        BinOp::Lt => "<",
        BinOp::Le => "<=",
        BinOp::Gt => ">",
        BinOp::Ge => ">=",
        BinOp::And => "&&",
        BinOp::Or => "||",
    }
}

/// The call context a Foundry test step's expressions read: `msg::sender` is
/// the caller of the subject call, `sys::address` the subject itself. Route
/// code never sets it; inside a test, `msg.sender` / `address(this)` would be
/// Forge's default sender and the test contract.
#[derive(Clone, Debug)]
pub(crate) struct TestCallContext {
    pub sender: String,
    pub subject: String,
    /// The `msg { value }` pending for the step's call; `msg::value` is
    /// that value, or 0 when none is.
    pub value: Option<String>,
}

thread_local! {
    static TEST_CALL_CONTEXT: std::cell::RefCell<Option<TestCallContext>> =
        const { std::cell::RefCell::new(None) };
}

/// Installs `ctx` until the guard drops, then restores the previous context.
/// The call context of the test step being generated, if any.
pub(crate) fn current_test_call_context() -> Option<TestCallContext> {
    TEST_CALL_CONTEXT.with(|c| c.borrow().clone())
}

pub(crate) fn scoped_test_call_context(ctx: Option<TestCallContext>) -> TestCallContextGuard {
    TestCallContextGuard(TEST_CALL_CONTEXT.with(|c| c.replace(ctx)))
}

pub(crate) struct TestCallContextGuard(Option<TestCallContext>);

impl Drop for TestCallContextGuard {
    fn drop(&mut self) {
        let prev = self.0.take();
        TEST_CALL_CONTEXT.with(|c| *c.borrow_mut() = prev);
    }
}

pub(crate) fn sol_msg_field(field: &str) -> Option<&'static str> {
    match field {
        "sender" => Some("msg.sender"),
        "value" => Some("msg.value"),
        "timestamp" | "createdAt" => Some("block.timestamp"),
        "logicaltime" => Some("block.number"),
        // `msg::int` / `msg::ext` distinguish internal vs external TVM
        // messages; on EVM every entry point is "external", so `int`
        // is always false and `ext` is always true.
        "int" => Some("false"),
        "ext" => Some("true"),
        // `msg::body` and `msg::currencies` and `msg::pubkey` are TVM-
        // specific (raw cell body, ECC-7 currency map, sender pubkey).
        // None of them have an EVM analogue — fall through to None so
        // the validator can flag use sites with E12.
        _ => None,
    }
}

pub(crate) fn sol_sys_field(field: &str) -> Option<&'static str> {
    match field {
        // `sys::*` carries portable system-context reads. The
        // canonical cross-target names are listed first; the older
        // TVM-flavoured aliases (`now`, `logicaltime`, `rnd_seed`)
        // remain for backwards compatibility.
        "timestamp" | "now" => Some("block.timestamp"),
        "block_number" | "logicaltime" => Some("block.number"),
        "prevrandao" | "rnd_seed" => Some("uint256(block.prevrandao)"),
        "address" => Some("address(this)"),
        "balance" => Some("address(this).balance"),
        "coinbase" => Some("block.coinbase"),
        "chainid" => Some("block.chainid"),
        "basefee" => Some("block.basefee"),
        "gas_left" => Some("gasleft()"),
        // EIP-4844 / Cancun: per-block blob base fee. Lives in
        // `block.*` like its sibling base-fee accessor.
        "blobbasefee" => Some("block.blobbasefee"),
        // Transaction-context reads: `tx.origin` (the EOA that
        // initiated the call chain) and `tx.gasprice` (the legacy /
        // effective gas price of the current transaction). These
        // sit in `sys::*` rather than `evm::*` because they are
        // zero-arg context reads rather than precompile-style
        // function calls.
        "origin" => Some("tx.origin"),
        "gasprice" => Some("tx.gasprice"),
        // `sys::pubkey` / `sys::seqno` are TVM-only (the contract's
        // own keypair). EVM has no equivalent — the validator should
        // route these to E12. Falling through to None surfaces the
        // "/* unsupported expr */" sentinel if someone bypasses it.
        _ => None,
    }
}

/// Mirrors the arms of [`gen_evm_ns`].
pub(crate) fn evm_ns_call_supported(name: &str, arity: usize) -> bool {
    match name {
        "ecrecover" => arity == 4,
        "keccak256Packed" | "sha256" | "ripemd160" => arity >= 1,
        "keccak256" | "balance" | "blockhash" | "codeSize" => arity == 1,
        "encodeCall" => arity >= 1,
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// `evm::*` namespace lowering (adapter domain)
// ---------------------------------------------------------------------------
// reserved for **state-changing / EVM-specific impure operations** that
// have no portable analogue (future: `evm::selfdestruct`, `evm::create2(...)`,
// direct opcode access, etc.). Pure reads of system context (timestamp,
// address, balance, block number, ...) belong in `sys::*` instead.
//

// ---------------------------------------------------------------------------
// Expression lowering — adapter entry (`gen_expr`) + hoisted variant
// ---------------------------------------------------------------------------

/// Quote a string value as a Solidity literal. Non-ASCII text needs the
/// `unicode"..."` form; plain literals accept printable ASCII only.
pub(crate) fn solidity_string_literal(v: &str) -> String {
    let mut out = String::with_capacity(v.len() + 2);
    for c in v.chars() {
        match c {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 || c as u32 == 0x7f => out.push_str(&format!("\\x{:02x}", c as u32)),
            c => out.push(c),
        }
    }
    if v.is_ascii() {
        format!("\"{out}\"")
    } else {
        format!("unicode\"{out}\"")
    }
}

// ---------------------------------------------------------------------------
// Expression lowering — hoisted (can emit pre-statements)
// ---------------------------------------------------------------------------
