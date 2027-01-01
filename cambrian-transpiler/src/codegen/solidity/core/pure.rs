// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! EVM codegen — pure functions, macros, stdlib helper free functions.

use super::checked::{gen_checked_pure_fn, Frame};
use super::ctx::EvmCtx;
use crate::ir::checked::TypedProgram;
use super::scratch::EmitScratch;
use crate::ast::{Expr, ExprKind, Program, PureFn, RouteAction};
use std::cell::RefCell;

// ---------------------------------------------------------------------------
// Pure function and macro lowering (Phase EVM-5)
// ---------------------------------------------------------------------------

pub(crate) fn gen_program_pure_fns(
    program: &Program,
    typed: &TypedProgram,
    ctx: &EvmCtx,
    scratch: &RefCell<EmitScratch>,
) -> String {
    if program.pure_fns.is_empty() {
        return String::new();
    }
    let mut out = String::new();
    for pf in &program.pure_fns {
        out.push_str(&gen_selected(pf, None, typed, ctx, scratch));
        out.push('\n');
    }
    out
}

/// A pure function is printed from the checked IR. One the checker rejects
/// (a checker error, see `validate/rules/checked.rs`) or does not select (X01
/// / V78) becomes an unlowered-value marker, which fails the transpile at the
/// write boundary.
pub(crate) fn gen_selected(
    pf: &PureFn,
    library: Option<&str>,
    typed: &TypedProgram,
    ctx: &EvmCtx,
    scratch: &RefCell<EmitScratch>,
) -> String {
    let frame = match library {
        Some(_) => Frame::Library,
        None => Frame::Free,
    };
    if let Some(f) = typed.pure_fn(library, &pf.name) {
        return gen_checked_pure_fn(f, frame, &typed.total_fns, ctx, scratch);
    }
    let owner = match library {
        Some(l) => format!("{l}::{}", pf.name),
        None => pf.name.clone(),
    };
    let indent = if frame == Frame::Library { "    " } else { "" };
    let (code, message) = match typed.errors.iter().find(|e| e.owner == owner) {
        Some(e) => (e.code, e.message.clone()),
        None => ("X01", "this `pure fn` has no Solidity lowering".to_owned()),
    };
    format!(
        "{indent}// {code}: `{owner}`: {message} {}\n",
        crate::codegen::solidity::unlowered::UNLOWERED_VALUE_MARKER
    )
}

// ---------------------------------------------------------------------------
// Phase EVM-15 H3 (Cluster B): Cambrian stdlib helpers
// ---------------------------------------------------------------------------
//
// These mirror the Acki Nacki `cam_*` helpers in
// `src/codegen/expr.rs` (`muldiv`, `divc`, `divr`, …). On EVM the
// helpers are emitted as Solidity *free functions* (file-scope,
// before the contract body). Bare `min` / `max` / `clamp` / `divc` /
// `divr` / `divmod` keep those names so a user `pure fn` can shadow
// them; `std::math::<name>` rewrites to `_cam_std_<name>` /
// `_cam_muldiv` and is never shadowed.
//
// Helpers are emitted lazily: a pre-pass over the program AST
// detects which names are actually used, and only those helpers
// land in the output. This keeps the generated Solidity small for
// fixtures that don't rely on the stdlib.

pub(crate) const STDLIB_FN_NAMES: &[&str] =
    &["min", "max", "clamp", "muldiv", "divc", "divr", "divmod"];

/// `std::math::<name>` lowers to `_cam_std_<name>` so a user `pure fn`
/// with the same name never captures the namespaced call.
pub(crate) const STD_MATH_PREFIXED: &[&str] = &["min", "max", "clamp", "divc", "divr", "divmod"];

pub(crate) fn stdlib_fn_used_in_expr(expr: &Expr, name: &str) -> bool {
    match &expr.kind {
        ExprKind::FnCall(n, args) => n == name || args.iter().any(|a| stdlib_fn_used_in_expr(a, name)),
        ExprKind::BinOp(l, _, r) => stdlib_fn_used_in_expr(l, name) || stdlib_fn_used_in_expr(r, name),
        ExprKind::UnaryOp(_, e) => stdlib_fn_used_in_expr(e, name),
        ExprKind::Index(b, k) => stdlib_fn_used_in_expr(b, name) || stdlib_fn_used_in_expr(k, name),
        ExprKind::FieldAccess(b, _) => stdlib_fn_used_in_expr(b, name),
        ExprKind::MethodCall(b, _, args) => {
            stdlib_fn_used_in_expr(b, name) || args.iter().any(|a| stdlib_fn_used_in_expr(a, name))
        }
        ExprKind::NamespacedCall { args, .. } => args.iter().any(|a| stdlib_fn_used_in_expr(a, name)),
        ExprKind::If(c, t, e) => {
            stdlib_fn_used_in_expr(c, name)
                || stdlib_fn_used_in_expr(t, name)
                || e.as_ref()
                    .map_or(false, |x| stdlib_fn_used_in_expr(x, name))
        }
        ExprKind::Let(_, v, b) => stdlib_fn_used_in_expr(v, name) || stdlib_fn_used_in_expr(b, name),
        ExprKind::Match(s, arms) => {
            stdlib_fn_used_in_expr(s, name)
                || arms.iter().any(|a| stdlib_fn_used_in_expr(&a.body, name))
        }
        ExprKind::Tuple(items) | ExprKind::ArrayLit(items) => {
            items.iter().any(|i| stdlib_fn_used_in_expr(i, name))
        }
        ExprKind::RecordConstruct(_, fields) | ExprKind::RecordUpdate(_, fields) => {
            fields.iter().any(|(_, v)| stdlib_fn_used_in_expr(v, name))
        }
        ExprKind::Cast(e, _) | ExprKind::Some(e) => stdlib_fn_used_in_expr(e, name),
        ExprKind::Range(a, b) => stdlib_fn_used_in_expr(a, name) || stdlib_fn_used_in_expr(b, name),
        ExprKind::For(_, iter, body) => {
            stdlib_fn_used_in_expr(iter, name) || stdlib_fn_used_in_expr(body, name)
        }
        ExprKind::EnumVariantWithData(_, _, args) => {
            args.iter().any(|a| stdlib_fn_used_in_expr(a, name))
        }
        _ => false,
    }
}

pub(crate) fn stdlib_fn_used_in_action(action: &RouteAction, name: &str) -> bool {
    match action {
        RouteAction::Return { values } => values.iter().any(|v| stdlib_fn_used_in_expr(v, name)),
        RouteAction::Send {
            args,
            dest,
            send_options,
            ..
        } => {
            args.iter().any(|a| stdlib_fn_used_in_expr(a, name))
                || stdlib_fn_used_in_expr(dest, name)
                || send_options
                    .as_ref()
                    .map_or(false, |e| stdlib_fn_used_in_expr(e, name))
        }
        RouteAction::Conditional {
            condition,
            then_actions,
            else_actions,
        } => {
            stdlib_fn_used_in_expr(condition, name)
                || then_actions
                    .iter()
                    .any(|a| stdlib_fn_used_in_action(a, name))
                || else_actions
                    .iter()
                    .any(|a| stdlib_fn_used_in_action(a, name))
        }
        RouteAction::Let { value, .. } => stdlib_fn_used_in_expr(value, name),
        RouteAction::Effect { args, .. } => args.iter().any(|a| stdlib_fn_used_in_expr(a, name)),
        RouteAction::Deploy {
            send_options,
            constructor_args,
            ..
        } => {
            send_options
                .as_ref()
                .map_or(false, |e| stdlib_fn_used_in_expr(e, name))
                || constructor_args
                    .iter()
                    .any(|a| stdlib_fn_used_in_expr(a, name))
        }
        RouteAction::OnRevert { action, throw } => stdlib_fn_used_in_action(action, name) || stdlib_fn_used_in_action(throw, name),
        RouteAction::Rescue { action, .. } => stdlib_fn_used_in_action(action, name),
        RouteAction::CallRoute { args, .. } => args.iter().any(|a| stdlib_fn_used_in_expr(a, name)),
        RouteAction::VarCall {
            args,
            dest,
            send_options,
            ..
        } => {
            args.iter().any(|a| stdlib_fn_used_in_expr(a, name))
                || stdlib_fn_used_in_expr(dest, name)
                || send_options
                    .as_ref()
                    .map_or(false, |e| stdlib_fn_used_in_expr(e, name))
        }
        RouteAction::UpdateCode {
            update_args,
            callback_args,
            ..
        } => {
            update_args.iter().any(|a| stdlib_fn_used_in_expr(a, name))
                || callback_args
                    .iter()
                    .any(|a| stdlib_fn_used_in_expr(a, name))
        }
        RouteAction::For { iter, body, .. } => {
            stdlib_fn_used_in_expr(iter, name)
                || body.iter().any(|a| stdlib_fn_used_in_action(a, name))
        }
        RouteAction::Throw { .. } => false,
        RouteAction::ThrowCustom { args, .. } => {
            args.iter().any(|a| stdlib_fn_used_in_expr(a, name))
        }
        RouteAction::Emit { args, .. } => args.iter().any(|a| stdlib_fn_used_in_expr(a, name)),
    }
}

pub(crate) fn stdlib_fn_used_in_program(program: &Program, name: &str) -> bool {
    for ent in &program.entities {
        for r in &ent.routes {
            if r.body
                .all_actions()
                .iter()
                .any(|a| stdlib_fn_used_in_action(a, name))
            {
                return true;
            }
            for w in &r.where_clauses {
                if stdlib_fn_used_in_expr(&w.condition, name) {
                    return true;
                }
            }
        }
        for m in &ent.members {
            if let Some(d) = &m.default_value {
                if stdlib_fn_used_in_expr(d, name) {
                    return true;
                }
            }
            for t in &m.transforms {
                if stdlib_fn_used_in_expr(&t.body, name) {
                    return true;
                }
            }
        }
    }
    // Macro bodies are inlined at their use sites; library functions are
    // emitted beside the program's.
    let macros = program.entities.iter().flat_map(|e| e.macros.iter().map(|m| &m.body));
    let fns = program
        .pure_fns
        .iter()
        .chain(program.libraries.iter().flat_map(|l| l.pure_fns.iter()))
        .map(|pf| &pf.body);
    macros.chain(fns).any(|body| stdlib_fn_used_in_expr(body, name))
}

/// `std::crypto::sha256` lowers to `bytes`; a `Vec<u8>` (`uint8[]`) slot
/// takes it through this copy.
pub(crate) const CAM_BYTES_TO_U8S_HELPER: &str = "function _cam_bytes_to_u8s(bytes memory b) pure returns (uint8[] memory out) { out = new uint8[](b.length); for (uint256 i = 0; i < b.length; ++i) { out[i] = uint8(b[i]); } }\n";

pub(crate) fn stdlib_helper_solidity(name: &str) -> Option<&'static str> {
    Some(match name {
        "min" => "function min(uint256 a, uint256 b) pure returns (uint256) { return a < b ? a : b; }\n",
        "max" => "function max(uint256 a, uint256 b) pure returns (uint256) { return a > b ? a : b; }\n",
        "clamp" => "function clamp(uint256 x, uint256 lo, uint256 hi) pure returns (uint256) { return x < lo ? lo : (x > hi ? hi : x); }\n",
        // `floor(a * b / z)` with a 512-bit intermediate (`cam_muldiv`).
        "muldiv" => CAM_STD_MULDIV_WIDE_HELPER,
        // Ceiling division — semantics match TVM Solidity `divc`.
        "divc" => "function divc(uint256 a, uint256 b) pure returns (uint256) { return a / b + (a % b == 0 ? 0 : 1); }\n",
        // Rounding division — semantics match TVM Solidity `divr`.
        "divr" => "function divr(uint256 a, uint256 b) pure returns (uint256) { uint256 r = a % b; return a / b + (r >= b - r ? 1 : 0); }\n",
        "divmod" => "function divmod(uint256 a, uint256 b) pure returns (uint256, uint256) { return (a / b, a % b); }\n",
        _ => return None,
    })
}

pub(crate) fn gen_stdlib_helpers(program: &Program) -> String {
    let mut out = String::new();
    let mut emitted: std::collections::HashSet<&'static str> = std::collections::HashSet::new();
    let needs_muldiv = stdlib_fn_used_in_program(program, "muldiv")
        || std_ns_call_used_in_program(program, "std::math", "muldiv")
        || std_ns_call_used_in_program(program, "std::math", "muldivmod");
    for &name in STDLIB_FN_NAMES {
        // Skip the built-in helper if the user has defined a pure fn
        // with the same name — the user's definition wins at every
        // call site and emitting both produces a Solidity duplicate-
        // function error (e.g. `pure fn min(a: U256, b: U256)` in
        // examples/uniswap-v2/UniswapV2Pair.cam shadows the
        // `min(uint256, uint256)` helper below).
        //
        // `muldiv` is exempt: it emits as `_cam_muldiv`, which cannot
        // collide with a user `pure fn muldiv`, and `std::math::muldiv`
        // / `muldivmod` still need the helper.
        if name != "muldiv" && program.pure_fns.iter().any(|pf| pf.name == name) {
            continue;
        }
        let used = if name == "muldiv" {
            needs_muldiv
        } else {
            stdlib_fn_used_in_program(program, name)
        };
        if used {
            if let Some(body) = stdlib_helper_solidity(name) {
                out.push_str(body);
                emitted.insert(name);
            }
        }
    }
    let minmax = std_ns_call_used_in_program(program, "std::math", "minmax");
    for name in STD_MATH_PREFIXED {
        let used = std_ns_call_used_in_program(program, "std::math", name)
            || (minmax && (*name == "min" || *name == "max"));
        if used {
            if let Some(body) = stdlib_helper_solidity(name) {
                out.push_str(&body.replacen(
                    &format!("function {}(", name),
                    &format!("function _cam_std_{}(", name),
                    1,
                ));
            }
        }
    }
    if method_used_in_program(program, "split") {
        out.push_str(CAM_STRING_SPLIT_HELPER);
    }
    if std_ns_call_used_in_program(program, "std::crypto", "sha256") {
        out.push_str(CAM_BYTES_TO_U8S_HELPER);
    }
    out.push_str(&gen_std_ns_evm_helpers(program));
    if !out.is_empty() {
        out.push('\n');
    }
    super::types::rename_helper_defs(&out)
}

/// Every `std` helper definition `gen_stdlib_helpers` can print, named as it
/// prints them: the candidates a generated test file may call.
pub(crate) fn all_stdlib_helper_defs() -> String {
    let mut out = String::new();
    for &name in STDLIB_FN_NAMES {
        if let Some(body) = stdlib_helper_solidity(name) {
            out.push_str(body);
        }
    }
    for name in STD_MATH_PREFIXED {
        if let Some(body) = stdlib_helper_solidity(name) {
            out.push_str(&body.replacen(&format!("function {}(", name), &format!("function _cam_std_{}(", name), 1));
        }
    }
    for body in [
        CAM_STRING_SPLIT_HELPER,
        CAM_BYTES_TO_U8S_HELPER,
        CAM_STD_POW_HELPER,
        CAM_STD_MODPOW2_HELPER,
        CAM_STD_ABS_HELPER,
        CAM_STD_SIGN_HELPER,
        CAM_STD_MULDIVMOD_HELPER,
        CAM_STD_TRY_PARSE_RADIX_HELPER,
        CAM_STD_TRY_PARSE_RADIX_SIGNED_HELPER,
        CAM_STD_ITOA_HELPER,
        CAM_STD_FMT_HELPER,
        CAM_STD_FORMAT_PAD6_HELPER,
    ] {
        out.push_str(body);
    }
    super::types::rename_helper_defs(&out)
}

fn std_ns_call_used_in_expr(expr: &Expr, namespace: &str, name: &str) -> bool {
    match &expr.kind {
        ExprKind::NamespacedCall {
            namespace: ns,
            name: n,
            args,
            ..
        } => {
            ns == namespace && n == name
                || args
                    .iter()
                    .any(|a| std_ns_call_used_in_expr(a, namespace, name))
        }
        ExprKind::BinOp(l, _, r) => {
            std_ns_call_used_in_expr(l, namespace, name)
                || std_ns_call_used_in_expr(r, namespace, name)
        }
        ExprKind::UnaryOp(_, e) | ExprKind::FieldAccess(e, _) | ExprKind::Cast(e, _) | ExprKind::Some(e) => {
            std_ns_call_used_in_expr(e, namespace, name)
        }
        ExprKind::Index(b, k) => {
            std_ns_call_used_in_expr(b, namespace, name)
                || std_ns_call_used_in_expr(k, namespace, name)
        }
        ExprKind::MethodCall(b, _, args) => {
            std_ns_call_used_in_expr(b, namespace, name)
                || args
                    .iter()
                    .any(|a| std_ns_call_used_in_expr(a, namespace, name))
        }
        ExprKind::If(c, t, e) => {
            std_ns_call_used_in_expr(c, namespace, name)
                || std_ns_call_used_in_expr(t, namespace, name)
                || e.as_ref()
                    .map_or(false, |x| std_ns_call_used_in_expr(x, namespace, name))
        }
        ExprKind::Let(_, v, b) | ExprKind::For(_, v, b) => {
            std_ns_call_used_in_expr(v, namespace, name)
                || std_ns_call_used_in_expr(b, namespace, name)
        }
        ExprKind::Match(s, arms) => {
            std_ns_call_used_in_expr(s, namespace, name)
                || arms
                    .iter()
                    .any(|a| std_ns_call_used_in_expr(&a.body, namespace, name))
        }
        ExprKind::Tuple(items) | ExprKind::ArrayLit(items) | ExprKind::Block(items) => items
            .iter()
            .any(|i| std_ns_call_used_in_expr(i, namespace, name)),
        ExprKind::RecordConstruct(_, fields) | ExprKind::RecordUpdate(_, fields) => fields
            .iter()
            .any(|(_, v)| std_ns_call_used_in_expr(v, namespace, name)),
        ExprKind::Range(a, b) => {
            std_ns_call_used_in_expr(a, namespace, name)
                || std_ns_call_used_in_expr(b, namespace, name)
        }
        ExprKind::Closure(_, body) => std_ns_call_used_in_expr(body, namespace, name),
        ExprKind::MacroRef(_, args) | ExprKind::EnumVariantWithData(_, _, args) => args
            .iter()
            .any(|a| std_ns_call_used_in_expr(a, namespace, name)),
        ExprKind::FnCall(_, args) => args
            .iter()
            .any(|a| std_ns_call_used_in_expr(a, namespace, name)),
        _ => false,
    }
}

fn std_ns_call_used_in_action(action: &RouteAction, namespace: &str, name: &str) -> bool {
    match action {
        RouteAction::Return { values } => values
            .iter()
            .any(|v| std_ns_call_used_in_expr(v, namespace, name)),
        RouteAction::Send {
            args,
            dest,
            send_options,
            ..
        }
        | RouteAction::VarCall {
            args,
            dest,
            send_options,
            ..
        } => {
            args.iter()
                .any(|a| std_ns_call_used_in_expr(a, namespace, name))
                || std_ns_call_used_in_expr(dest, namespace, name)
                || send_options
                    .as_ref()
                    .map_or(false, |e| std_ns_call_used_in_expr(e, namespace, name))
        }
        RouteAction::Conditional {
            condition,
            then_actions,
            else_actions,
        } => {
            std_ns_call_used_in_expr(condition, namespace, name)
                || then_actions
                    .iter()
                    .any(|a| std_ns_call_used_in_action(a, namespace, name))
                || else_actions
                    .iter()
                    .any(|a| std_ns_call_used_in_action(a, namespace, name))
        }
        RouteAction::Let { value, .. } => std_ns_call_used_in_expr(value, namespace, name),
        RouteAction::Effect { args, .. } => args
            .iter()
            .any(|a| std_ns_call_used_in_expr(a, namespace, name)),
        RouteAction::Deploy {
            send_options,
            constructor_args,
            ..
        } => {
            send_options
                .as_ref()
                .map_or(false, |e| std_ns_call_used_in_expr(e, namespace, name))
                || constructor_args
                    .iter()
                    .any(|a| std_ns_call_used_in_expr(a, namespace, name))
        }
        RouteAction::OnRevert { action, throw } => std_ns_call_used_in_action(action, namespace, name) || std_ns_call_used_in_action(throw, namespace, name),
        RouteAction::Rescue { action, .. } => std_ns_call_used_in_action(action, namespace, name),
        RouteAction::CallRoute { args, .. }
        | RouteAction::Emit { args, .. }
        | RouteAction::ThrowCustom { args, .. } => args
            .iter()
            .any(|a| std_ns_call_used_in_expr(a, namespace, name)),
        RouteAction::UpdateCode {
            update_args,
            callback_args,
            ..
        } => {
            update_args
                .iter()
                .any(|a| std_ns_call_used_in_expr(a, namespace, name))
                || callback_args
                    .iter()
                    .any(|a| std_ns_call_used_in_expr(a, namespace, name))
        }
        RouteAction::For { iter, body, .. } => {
            std_ns_call_used_in_expr(iter, namespace, name)
                || body
                    .iter()
                    .any(|a| std_ns_call_used_in_action(a, namespace, name))
        }
        RouteAction::Throw { .. } => false,
    }
}

fn std_ns_call_used_in_program(program: &Program, namespace: &str, name: &str) -> bool {
    for ent in &program.entities {
        for r in &ent.routes {
            if r.body
                .all_actions()
                .iter()
                .any(|a| std_ns_call_used_in_action(a, namespace, name))
            {
                return true;
            }
            for w in &r.where_clauses {
                if std_ns_call_used_in_expr(&w.condition, namespace, name) {
                    return true;
                }
            }
        }
        for m in &ent.members {
            if let Some(d) = &m.default_value {
                if std_ns_call_used_in_expr(d, namespace, name) {
                    return true;
                }
            }
            for t in &m.transforms {
                if std_ns_call_used_in_expr(&t.body, namespace, name) {
                    return true;
                }
            }
        }
    }
    // Macro bodies are inlined at their use sites; library functions are
    // emitted beside the program's.
    let macros = program.entities.iter().flat_map(|e| e.macros.iter().map(|m| &m.body));
    let fns = program
        .pure_fns
        .iter()
        .chain(program.libraries.iter().flat_map(|l| l.pure_fns.iter()))
        .map(|pf| &pf.body);
    macros.chain(fns).any(|body| std_ns_call_used_in_expr(body, namespace, name))
}

fn std_format_pad6_used_in_expr(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::NamespacedCall {
            namespace,
            name,
            args,
            ..
        } if namespace == "std::str" && name == "format" => {
            args.first()
                .is_some_and(|fmt| matches!(&fmt.kind, ExprKind::StringLiteral(s) if s == "{:06}"))
                || args.iter().any(std_format_pad6_used_in_expr)
        }
        ExprKind::BinOp(l, _, r) => std_format_pad6_used_in_expr(l) || std_format_pad6_used_in_expr(r),
        ExprKind::UnaryOp(_, e) | ExprKind::FieldAccess(e, _) | ExprKind::Cast(e, _) | ExprKind::Some(e) => {
            std_format_pad6_used_in_expr(e)
        }
        ExprKind::Index(b, k) => std_format_pad6_used_in_expr(b) || std_format_pad6_used_in_expr(k),
        ExprKind::MethodCall(b, _, args) => {
            std_format_pad6_used_in_expr(b) || args.iter().any(std_format_pad6_used_in_expr)
        }
        ExprKind::If(c, t, e) => {
            std_format_pad6_used_in_expr(c)
                || std_format_pad6_used_in_expr(t)
                || e.as_ref()
                    .map_or(false, |x| std_format_pad6_used_in_expr(x))
        }
        ExprKind::Let(_, v, b) | ExprKind::For(_, v, b) => {
            std_format_pad6_used_in_expr(v) || std_format_pad6_used_in_expr(b)
        }
        ExprKind::Match(s, arms) => {
            std_format_pad6_used_in_expr(s)
                || arms.iter().any(|a| std_format_pad6_used_in_expr(&a.body))
        }
        ExprKind::Tuple(items) | ExprKind::ArrayLit(items) | ExprKind::Block(items) => {
            items.iter().any(std_format_pad6_used_in_expr)
        }
        ExprKind::RecordConstruct(_, fields) | ExprKind::RecordUpdate(_, fields) => {
            fields.iter().any(|(_, v)| std_format_pad6_used_in_expr(v))
        }
        ExprKind::Range(a, b) => std_format_pad6_used_in_expr(a) || std_format_pad6_used_in_expr(b),
        ExprKind::Closure(_, body) => std_format_pad6_used_in_expr(body),
        ExprKind::MacroRef(_, args) | ExprKind::EnumVariantWithData(_, _, args) => {
            args.iter().any(std_format_pad6_used_in_expr)
        }
        ExprKind::FnCall(_, args) => args.iter().any(std_format_pad6_used_in_expr),
        _ => false,
    }
}

fn std_format_pad6_used_in_program(program: &Program) -> bool {
    for ent in &program.entities {
        for r in &ent.routes {
            for w in &r.where_clauses {
                if std_format_pad6_used_in_expr(&w.condition) {
                    return true;
                }
            }
            if r.body
                .all_actions()
                .iter()
                .any(|a| std_format_pad6_used_in_action(a))
            {
                return true;
            }
        }
        for m in &ent.members {
            if let Some(d) = &m.default_value {
                if std_format_pad6_used_in_expr(d) {
                    return true;
                }
            }
            for t in &m.transforms {
                if std_format_pad6_used_in_expr(&t.body) {
                    return true;
                }
            }
        }
    }
    program
        .pure_fns
        .iter()
        .any(|pf| std_format_pad6_used_in_expr(&pf.body))
}

fn std_format_pad6_used_in_action(action: &RouteAction) -> bool {
    match action {
        RouteAction::Return { values } => values.iter().any(std_format_pad6_used_in_expr),
        RouteAction::Send {
            args,
            dest,
            send_options,
            ..
        }
        | RouteAction::VarCall {
            args,
            dest,
            send_options,
            ..
        } => {
            args.iter().any(std_format_pad6_used_in_expr)
                || std_format_pad6_used_in_expr(dest)
                || send_options
                    .as_ref()
                    .map_or(false, |e| std_format_pad6_used_in_expr(e))
        }
        RouteAction::Conditional {
            condition,
            then_actions,
            else_actions,
        } => {
            std_format_pad6_used_in_expr(condition)
                || then_actions.iter().any(std_format_pad6_used_in_action)
                || else_actions.iter().any(std_format_pad6_used_in_action)
        }
        RouteAction::Let { value, .. } => std_format_pad6_used_in_expr(value),
        RouteAction::Effect { args, .. } => args.iter().any(std_format_pad6_used_in_expr),
        RouteAction::Deploy {
            send_options,
            constructor_args,
            ..
        } => {
            send_options
                .as_ref()
                .map_or(false, |e| std_format_pad6_used_in_expr(e))
                || constructor_args.iter().any(std_format_pad6_used_in_expr)
        }
        RouteAction::OnRevert { action, throw } => std_format_pad6_used_in_action(action) || std_format_pad6_used_in_action(throw),
        RouteAction::Rescue { action, .. } => std_format_pad6_used_in_action(action),
        RouteAction::CallRoute { args, .. }
        | RouteAction::Emit { args, .. }
        | RouteAction::ThrowCustom { args, .. } => args.iter().any(std_format_pad6_used_in_expr),
        RouteAction::UpdateCode {
            update_args,
            callback_args,
            ..
        } => {
            update_args.iter().any(std_format_pad6_used_in_expr)
                || callback_args.iter().any(std_format_pad6_used_in_expr)
        }
        RouteAction::For { iter, body, .. } => {
            std_format_pad6_used_in_expr(iter) || body.iter().any(std_format_pad6_used_in_action)
        }
        RouteAction::Throw { .. } => false,
    }
}

fn gen_std_ns_evm_helpers(program: &Program) -> String {
    let mut out = String::new();
    if std_ns_call_used_in_program(program, "std::math", "pow") {
        out.push_str(CAM_STD_POW_HELPER);
    }
    if std_ns_call_used_in_program(program, "std::math", "modpow2") {
        out.push_str(CAM_STD_MODPOW2_HELPER);
    }
    if std_ns_call_used_in_program(program, "std::math", "abs") {
        out.push_str(CAM_STD_ABS_HELPER);
    }
    if std_ns_call_used_in_program(program, "std::math", "sign") {
        out.push_str(CAM_STD_SIGN_HELPER);
    }
    if std_ns_call_used_in_program(program, "std::math", "muldivmod") {
        out.push_str(CAM_STD_MULDIVMOD_HELPER);
    }
    if crate::codegen::std_str::std_str_parse_used_in_program(program) {
        out.push_str(CAM_STD_TRY_PARSE_RADIX_HELPER);
        if crate::codegen::std_str::std_str_parse_needs_signed_helper(program) {
            out.push_str(CAM_STD_TRY_PARSE_RADIX_SIGNED_HELPER);
        }
    }
    if std_ns_call_used_in_program(program, "std::str", "format") {
        out.push_str(CAM_STD_ITOA_HELPER);
        out.push_str(CAM_STD_FMT_HELPER);
        if std_format_pad6_used_in_program(program) {
            out.push_str(CAM_STD_FORMAT_PAD6_HELPER);
        }
    }
    out
}

/// True when any `.<method>(...)` call appears in the program AST.
fn method_used_in_expr(expr: &Expr, method: &str) -> bool {
    match &expr.kind {
        ExprKind::MethodCall(b, m, args) => {
            m == method
                || method_used_in_expr(b, method)
                || args.iter().any(|a| method_used_in_expr(a, method))
        }
        ExprKind::FnCall(_, args) | ExprKind::NamespacedCall { args, .. } => {
            args.iter().any(|a| method_used_in_expr(a, method))
        }
        ExprKind::BinOp(l, _, r) => method_used_in_expr(l, method) || method_used_in_expr(r, method),
        ExprKind::UnaryOp(_, e) | ExprKind::FieldAccess(e, _) | ExprKind::Cast(e, _) | ExprKind::Some(e) => {
            method_used_in_expr(e, method)
        }
        ExprKind::Index(b, k) => method_used_in_expr(b, method) || method_used_in_expr(k, method),
        ExprKind::If(c, t, e) => {
            method_used_in_expr(c, method)
                || method_used_in_expr(t, method)
                || e.as_ref().map_or(false, |x| method_used_in_expr(x, method))
        }
        ExprKind::Let(_, v, b) => method_used_in_expr(v, method) || method_used_in_expr(b, method),
        ExprKind::Match(s, arms) => {
            method_used_in_expr(s, method)
                || arms.iter().any(|a| method_used_in_expr(&a.body, method))
        }
        ExprKind::Tuple(items) | ExprKind::Block(items) => {
            items.iter().any(|i| method_used_in_expr(i, method))
        }
        ExprKind::RecordConstruct(_, fields) | ExprKind::RecordUpdate(_, fields) => {
            fields.iter().any(|(_, v)| method_used_in_expr(v, method))
        }
        ExprKind::Range(a, b) => method_used_in_expr(a, method) || method_used_in_expr(b, method),
        ExprKind::Closure(_, body) => method_used_in_expr(body, method),
        ExprKind::MacroRef(_, args) | ExprKind::EnumVariantWithData(_, _, args) => {
            args.iter().any(|a| method_used_in_expr(a, method))
        }
        _ => false,
    }
}

fn method_used_in_action(action: &RouteAction, method: &str) -> bool {
    match action {
        RouteAction::Return { values } => values.iter().any(|v| method_used_in_expr(v, method)),
        RouteAction::Send {
            args,
            dest,
            send_options,
            ..
        }
        | RouteAction::VarCall {
            args,
            dest,
            send_options,
            ..
        } => {
            args.iter().any(|a| method_used_in_expr(a, method))
                || method_used_in_expr(dest, method)
                || send_options
                    .as_ref()
                    .map_or(false, |e| method_used_in_expr(e, method))
        }
        RouteAction::Conditional {
            condition,
            then_actions,
            else_actions,
        } => {
            method_used_in_expr(condition, method)
                || then_actions
                    .iter()
                    .any(|a| method_used_in_action(a, method))
                || else_actions
                    .iter()
                    .any(|a| method_used_in_action(a, method))
        }
        RouteAction::Let { value, .. } => method_used_in_expr(value, method),
        RouteAction::CallRoute { args, .. }
        | RouteAction::Effect { args, .. }
        | RouteAction::Emit { args, .. }
        | RouteAction::ThrowCustom { args, .. } => {
            args.iter().any(|a| method_used_in_expr(a, method))
        }
        RouteAction::Deploy {
            send_options,
            constructor_args,
            ..
        } => {
            send_options
                .as_ref()
                .map_or(false, |e| method_used_in_expr(e, method))
                || constructor_args
                    .iter()
                    .any(|a| method_used_in_expr(a, method))
        }
        RouteAction::OnRevert { action, throw } => method_used_in_action(action, method) || method_used_in_action(throw, method),
        RouteAction::Rescue { action, .. } => method_used_in_action(action, method),
        RouteAction::For { iter, body, .. } => {
            method_used_in_expr(iter, method)
                || body.iter().any(|a| method_used_in_action(a, method))
        }
        RouteAction::UpdateCode {
            update_args,
            callback_args,
            ..
        } => {
            update_args.iter().any(|a| method_used_in_expr(a, method))
                || callback_args.iter().any(|a| method_used_in_expr(a, method))
        }
        _ => false,
    }
}

fn method_used_in_program(program: &Program, method: &str) -> bool {
    for e in &program.entities {
        for r in &e.routes {
            if r.body
                .all_actions()
                .iter()
                .any(|a| method_used_in_action(a, method))
            {
                return true;
            }
            for w in &r.where_clauses {
                if method_used_in_expr(&w.condition, method) {
                    return true;
                }
            }
        }
        for m in &e.members {
            for t in &m.transforms {
                if method_used_in_expr(&t.body, method) {
                    return true;
                }
            }
        }
    }
    for pf in &program.pure_fns {
        if method_used_in_expr(&pf.body, method) {
            return true;
        }
    }
    false
}

/// `std::str::format` placeholders, as in Rust: an integer (magnitude `n`)
/// right-aligned to `width` with spaces or zero-padded after the sign; a
/// string left-aligned to `width` characters (UTF-8 scalar values).
const CAM_STD_FMT_HELPER: &str = r#"function _cam_fmt_dec(uint256 n, bool neg, uint256 width, bool zero) pure returns (string memory) {
    uint256 len = 1;
    for (uint256 t = n / 10; t > 0; t /= 10) { ++len; }
    uint256 used = neg ? len + 1 : len;
    uint256 total = used < width ? width : used;
    uint256 pad = total - used;
    bytes memory out = new bytes(total);
    for (uint256 i = 0; i < total; ++i) { out[i] = (zero || i >= pad) ? bytes1("0") : bytes1(" "); }
    if (neg) out[zero ? 0 : pad] = "-";
    for (uint256 i = total; n > 0; n /= 10) { --i; out[i] = bytes1(uint8(48 + n % 10)); }
    return string(out);
}
function _cam_fmt_int(int256 v, uint256 width, bool zero) pure returns (string memory) {
    return v < 0 ? _cam_fmt_dec(uint256(-(v + 1)) + 1, true, width, zero) : _cam_fmt_dec(uint256(v), false, width, zero);
}
function _cam_fmt_str(string memory s, uint256 width) pure returns (string memory) {
    bytes memory b = bytes(s);
    uint256 chars = 0;
    for (uint256 i = 0; i < b.length; ++i) { if (uint8(b[i]) & 0xC0 != 0x80) ++chars; }
    if (chars >= width) return s;
    bytes memory pad = new bytes(width - chars);
    for (uint256 i = 0; i < pad.length; ++i) { pad[i] = " "; }
    return string.concat(s, string(pad));
}
"#;

const CAM_STD_ITOA_HELPER: &str = r#"function _cam_itoa(int256 v) pure returns (string memory) {
    if (v == 0) return "0";
    bool neg = v < 0;
    uint256 n = uint256(neg ? -v : v);
    bytes memory tmp = new bytes(78);
    uint256 len = 0;
    while (n > 0) {
        tmp[len] = bytes1(uint8(48 + (n % 10)));
        n /= 10;
        unchecked { ++len; }
    }
    bytes memory out = new bytes(neg ? len + 1 : len);
    uint256 j = 0;
    if (neg) { out[0] = "-"; j = 1; }
    for (uint256 k = 0; k < len; ++k) {
        out[j + k] = tmp[len - 1 - k];
    }
    return string(out);
}
"#;

// Port of `cambrian-core` `u512_mul` + `u512_div_by_u256` (`cam_muldiv`):
// 128-bit limbs, restoring division. A zero divisor panics `0x12` (even when
// `a` or `b` is zero), a quotient that does not fit `uint256` panics `0x11`.
// Named `_cam_muldiv` so it cannot collide with a user `pure fn muldiv`.
const CAM_STD_MULDIV_WIDE_HELPER: &str = r#"// floor(a * b / z) with a 512-bit intermediate (docs/STDLIB.md).
function _cam_muldiv(uint256 a, uint256 b, uint256 z) pure returns (uint256) {
    if (z == 0) {
        // Division by zero, even when a multiplicand is zero.
        assembly ("memory-safe") { mstore(0, 0x4e487b71) mstore(0x20, 0x12) revert(0x1c, 0x24) }
    }
    if (a == 0 || b == 0) return 0;
    (uint256 n_hi, uint256 n_lo) = _cam_u512_mul(a, b);
    return _cam_u512_div_u256(n_hi, n_lo, z);
}
function _cam_u512_mul(uint256 a, uint256 b) pure returns (uint256 n_hi, uint256 n_lo) {
    uint256 mask = type(uint128).max;
    uint256 a0 = a & mask;
    uint256 a1 = a >> 128;
    uint256 b0 = b & mask;
    uint256 b1 = b >> 128;
    uint256 c1;
    (n_lo, c1) = _cam_u512_mul_lo(a0, a1, b0, b1, mask);
    n_hi = _cam_u512_mul_hi(a0, a1, b0, b1, mask, c1);
}
function _cam_u512_mul_lo(uint256 a0, uint256 a1, uint256 b0, uint256 b1, uint256 mask) pure returns (uint256 n_lo, uint256 c1) {
    uint256 ll = a0 * b0;
    uint256 t = (ll >> 128) + ((a0 * b1) & mask);
    c1 = t >> 128;
    t = (t & mask) + ((a1 * b0) & mask);
    c1 += t >> 128;
    n_lo = ((t & mask) << 128) | (ll & mask);
}
function _cam_u512_mul_hi(uint256 a0, uint256 a1, uint256 b0, uint256 b1, uint256 mask, uint256 c1) pure returns (uint256 n_hi) {
    uint256 lh = a0 * b1;
    uint256 hl = a1 * b0;
    uint256 hh = a1 * b1;
    uint256 t = (lh >> 128) + (hl >> 128);
    uint256 c2 = t >> 128;
    t = (t & mask) + (hh & mask);
    c2 += t >> 128;
    t = (t & mask) + c1;
    c2 += t >> 128;
    n_hi = (((hh >> 128) + c2) << 128) | (t & mask);
}
function _cam_u512_div_u256(uint256 n_hi, uint256 n_lo, uint256 d) pure returns (uint256 quot) {
    if (n_hi == 0) return n_lo / d;
    if (n_hi >= d) {
        // The quotient needs more than 256 bits.
        assembly ("memory-safe") { mstore(0, 0x4e487b71) mstore(0x20, 0x11) revert(0x1c, 0x24) }
    }
    uint256 n_lz = _cam_clz(n_hi);
    uint256 d_lz = _cam_clz(d);
    if (n_lz > d_lz + 256) return 0;
    uint256 i = (256 + d_lz) - n_lz + 1;
    while (i > 0) {
        unchecked { --i; }
        (uint256 dsh_hi, uint256 dsh_lo) = _cam_u512_shl_u256(d, i);
        if (_cam_u512_gte(n_hi, n_lo, dsh_hi, dsh_lo)) {
            (n_hi, n_lo) = _cam_u512_sub(n_hi, n_lo, dsh_hi, dsh_lo);
            quot += uint256(1) << i;
        }
    }
}
function _cam_u512_gte(uint256 a_hi, uint256 a_lo, uint256 b_hi, uint256 b_lo) pure returns (bool) {
    return a_hi > b_hi || (a_hi == b_hi && a_lo >= b_lo);
}
function _cam_u512_sub(uint256 a_hi, uint256 a_lo, uint256 b_hi, uint256 b_lo) pure returns (uint256 hi, uint256 lo) {
    uint256 borrow = a_lo < b_lo ? 1 : 0;
    lo = borrow == 1 ? (type(uint256).max - b_lo + a_lo + 1) : a_lo - b_lo;
    hi = a_hi - b_hi - borrow;
}
function _cam_u512_shl_u256(uint256 v, uint256 shift) pure returns (uint256 hi, uint256 lo) {
    if (shift == 0) return (0, v);
    if (shift >= 512) return (0, 0);
    if (shift >= 256) {
        uint256 s = shift - 256;
        if (s == 0) return (v, 0);
        return (v << s, 0);
    }
    return (v >> (256 - shift), v << shift);
}
function _cam_clz(uint256 x) pure returns (uint256 n) {
    if (x == 0) return 256;
    n = 255;
    if (x >= 0x100000000000000000000000000000000) { x >>= 128; n -= 128; }
    if (x >= 0x10000000000000000) { x >>= 64; n -= 64; }
    if (x >= 0x100000000) { x >>= 32; n -= 32; }
    if (x >= 0x10000) { x >>= 16; n -= 16; }
    if (x >= 0x100) { x >>= 8; n -= 8; }
    if (x >= 0x10) { x >>= 4; n -= 4; }
    if (x >= 0x4) { x >>= 2; n -= 2; }
    if (x >= 0x2) { n -= 1; }
}
"#;

const CAM_STD_MULDIVMOD_HELPER: &str = r#"function _cam_muldivmod(uint256 x, uint256 y, uint256 z) pure returns (uint256 q, uint256 r) {
    q = _cam_muldiv(x, y, z);
    r = mulmod(x, y, z);
}
"#;

const CAM_STD_ABS_HELPER: &str = r#"function _cam_abs(uint256 x) pure returns (uint256) { return x; }
function _cam_abs(int256 x) pure returns (int256) { return x >= 0 ? x : -x; }
"#;

const CAM_STD_SIGN_HELPER: &str = r#"function _cam_sign(uint256 x) pure returns (int256) { return x > 0 ? int256(1) : int256(0); }
function _cam_sign(int256 x) pure returns (int256) {
    if (x > 0) return 1;
    if (x < 0) return -1;
    return 0;
}
"#;

const CAM_STD_POW_HELPER: &str = r#"function _cam_pow(uint256 base, uint256 exp) pure returns (uint256) {
    uint256 result = 1;
    while (exp > 0) {
        if (exp % 2 == 1) result = result * base;
        exp /= 2;
        // No square after the last bit: it may overflow without being used.
        if (exp > 0) base = base * base;
    }
    return result;
}
"#;

const CAM_STD_MODPOW2_HELPER: &str = r#"function _cam_modpow2(uint256 x, uint256 n) pure returns (uint256) {
    if (n >= 256) return x;
    return x & ((uint256(1) << n) - 1);
}
"#;

const CAM_STD_TRY_PARSE_RADIX_HELPER: &str = r#"function _cam_try_parse_radix(string memory s, uint256 radix, uint256 maxBits) pure returns (bool ok, uint256 value) {
    bytes memory b = bytes(s);
    uint256 i = 0;
    uint256 base = radix;
    if (b.length >= 2 && b[0] == "0" && (b[1] == "x" || b[1] == "X")) {
        if (base != 0 && base != 16) return (false, 0);
        base = 16;
        i = 2;
    } else if (base == 0) {
        base = 10;
    }
    if (base < 2 || base > 36) return (false, 0);
    if (i >= b.length) return (false, 0);
    uint256 maxV = maxBits >= 256 ? type(uint256).max : ((uint256(1) << maxBits) - 1);
    uint256 n = 0;
    for (; i < b.length; ++i) {
        uint8 c = uint8(b[i]);
        uint256 digit;
        if (c >= 48 && c <= 57) {
            digit = uint256(c - 48);
        } else if (c >= 65 && c <= 90) {
            digit = uint256(c - 55);
        } else if (c >= 97 && c <= 122) {
            digit = uint256(c - 87);
        } else {
            return (false, 0);
        }
        if (digit >= base) return (false, 0);
        if (n > type(uint256).max / base) return (false, 0);
        uint256 scaled = n * base;
        if (digit > type(uint256).max - scaled) return (false, 0);
        uint256 next = scaled + digit;
        if (next > maxV) return (false, 0);
        n = next;
    }
    return (true, n);
}

function _cam_parse_radix_or_zero(string memory s, uint256 radix, uint256 maxBits) pure returns (uint256) {
    (bool ok, uint256 v) = _cam_try_parse_radix(s, radix, maxBits);
    return ok ? v : 0;
}
"#;

const CAM_STD_TRY_PARSE_RADIX_SIGNED_HELPER: &str = r#"function _cam_try_parse_radix_signed(string memory s, uint256 radix, uint256 maxBits) pure returns (bool ok, int256 value) {
    bytes memory b = bytes(s);
    bool neg = false;
    uint256 i = 0;
    if (b.length > 0 && b[0] == "-") {
        neg = true;
        i = 1;
    }
    uint256 base = radix;
    if (b.length >= i + 2 && b[i] == "0" && (b[i + 1] == "x" || b[i + 1] == "X")) {
        if (base != 0 && base != 16) return (false, 0);
        base = 16;
        i += 2;
    } else if (base == 0) {
        base = 10;
    }
    if (base < 2 || base > 36) return (false, 0);
    if (i >= b.length) return (false, 0);
    uint256 maxPos = maxBits >= 256 ? type(uint256).max : ((uint256(1) << (maxBits - 1)) - 1);
    uint256 maxMag = neg ? (maxPos + 1) : maxPos;
    uint256 n = 0;
    for (; i < b.length; ++i) {
        uint8 c = uint8(b[i]);
        uint256 digit;
        if (c >= 48 && c <= 57) {
            digit = uint256(c - 48);
        } else if (c >= 65 && c <= 90) {
            digit = uint256(c - 55);
        } else if (c >= 97 && c <= 122) {
            digit = uint256(c - 87);
        } else {
            return (false, 0);
        }
        if (digit >= base) return (false, 0);
        if (n > type(uint256).max / base) return (false, 0);
        uint256 scaled = n * base;
        if (digit > type(uint256).max - scaled) return (false, 0);
        uint256 next = scaled + digit;
        if (next > maxMag) return (false, 0);
        n = next;
    }
    int256 out = neg ? -int256(n) : int256(n);
    return (true, out);
}

function _cam_parse_radix_signed_or_zero(string memory s, uint256 radix, uint256 maxBits) pure returns (int256) {
    (bool ok, int256 v) = _cam_try_parse_radix_signed(s, radix, maxBits);
    return ok ? v : int256(0);
}
"#;

const CAM_STD_FORMAT_PAD6_HELPER: &str = r#"function _cam_format_pad6(uint256 v, uint256 width) pure returns (string memory) {
    string memory t = _cam_itoa(int256(v));
    bytes memory tb = bytes(t);
    if (tb.length >= width) return t;
  bytes memory out = new bytes(width);
  uint256 pad = width - tb.length;
  for (uint256 i = 0; i < pad; ++i) { out[i] = "0"; }
  for (uint256 j = 0; j < tb.length; ++j) { out[pad + j] = tb[j]; }
  return string(out);
}
"#;

const CAM_STRING_SPLIT_HELPER: &str = r#"function _cam_string_split(string memory s, string memory delim) pure returns (string[] memory) {
    bytes memory sb = bytes(s);
    bytes memory db = bytes(delim);
    if (db.length == 0) {
        string[] memory one = new string[](1);
        one[0] = s;
        return one;
    }
    uint256 count = 1;
    for (uint256 i = 0; i + db.length <= sb.length; ++i) {
        bool match_ = true;
        for (uint256 j = 0; j < db.length; ++j) {
            if (sb[i + j] != db[j]) { match_ = false; break; }
        }
        if (match_) {
            unchecked { ++count; }
            i += db.length - 1;
        }
    }
    string[] memory parts = new string[](count);
    uint256 start = 0;
    uint256 idx = 0;
    for (uint256 i = 0; i + db.length <= sb.length; ++i) {
        bool match_ = true;
        for (uint256 j = 0; j < db.length; ++j) {
            if (sb[i + j] != db[j]) { match_ = false; break; }
        }
        if (match_) {
            parts[idx] = _cam_string_slice(sb, start, i);
            unchecked { ++idx; }
            start = i + db.length;
            i += db.length - 1;
        }
    }
    parts[idx] = _cam_string_slice(sb, start, sb.length);
    return parts;
}
function _cam_string_slice(bytes memory sb, uint256 start, uint256 end_) pure returns (string memory) {
    bytes memory out = new bytes(end_ - start);
    for (uint256 i = start; i < end_; ++i) {
        out[i - start] = sb[i];
    }
    return string(out);
}
"#;
