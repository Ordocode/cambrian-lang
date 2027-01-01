// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! EVM codegen — iteration / chain / fold lowering.

use crate::ast::Pattern;


// ---------------------------------------------------------------------------
// `for x in iter { body }` lowering on EVM
// ---------------------------------------------------------------------------
//
// Cambrian `for` is value-producing — on Acki Nacki it lowers to
// `(iter).map(|p| body).collect::<Vec<_>>()`. To preserve that semantics
// on EVM we materialise a memory array and fill it as the loop runs:
//
//     T[] memory _result = new T[](N);
//     for (uint256 _i = 0; _i < N; ++_i) {
//         <bind loop variable>;
//         <body statements>;
//         _result[_i] = <body value>;
//     }
//     // value of the for-expression == _result
//
// Supported iterator shapes:
//
//   * `ExprKind::Range(start, end)`           → loop bound `end - start`, `0` if reversed,
//     binding `T name = start + _i;`
//   * any other expression that resolves
//     to a `Vec<T>`-typed value           → loop bound `vec.length`,
//     binding `T name = vec[_i];`
//
// Limitations (still produce `E07` warnings + fallback reverts at codegen):
//
//   * Iterator-method chain *prefixes*
//     (`xs.iter().filter(...).map(...).take(N)`) — chain fusion / closure
//     inlining still TODO. Direct `.fold(init, |acc, x| body)` over a
//     `Range` or `Vec<T>` *is* supported — see `gen_fold_loop` below.
//   * Bodies whose value type cannot be inferred and whose result the
//     user actually consumes (we fall back to `uint256` / `bytes32`).
//
// Tuple-destructured patterns *are* supported when the iterator yields
// a tuple shape (currently only `m.iter()` for `HashMap<K, V>`; chain
// fusion lands in EVM-12 Batch B). See `IterElem::Tuple` and
// `bind_loop_pattern` below.

// ---------------------------------------------------------------------------
// EVM-12 Batch B: iterator-chain fusion
// ---------------------------------------------------------------------------
//
// Recognises chains of the form
//
//     <source> [ .iter() | .enumerate() | .filter(|p| body)
//              | .map(|p| body) | .take(n) ]*  ( .collect() | .fold(init, |acc, p| body) )
//
// and lowers them to a single Solidity for-loop. Each stage is inlined
// at codegen time:
//
//   * `.iter()` is a no-op pass-through (Vec is already iterable; for
//     HashMap sources `m.iter()` is recognised by `resolve_iter_source`
//     directly).
//   * `.enumerate()` wraps a scalar element into `(uint256, T)`.
//   * `.filter(|p| pred)` becomes `if (!pred) continue;`.
//   * `.map(|p| f)` rebinds the current value to the body's result.
//   * `.take(n)` becomes a counter + `if (taken >= n) break;`.
//   * `.collect()` materialises a `T[] memory` and trims via
//     `assembly { mstore(arr, len) }` (gas-friendly, single pass).
//   * `.fold(init, |acc, p| body)` threads `acc` across iterations.
//
// Closure parameters are introduced as fresh Solidity locals scoped to
// the stage's `{ ... }` block — Solidity allows shadowing across nested
// scopes, so two `.filter(|x| ...).map(|x| ...)` stages don't collide.

/// Collect leaf identifier names introduced by a pattern (idents,
/// deref-of-ident, tuple components recursively).
pub(crate) fn pattern_idents(pat: &Pattern) -> Vec<String> {
    let mut out = Vec::new();
    fn walk(p: &Pattern, out: &mut Vec<String>) {
        match p {
            Pattern::Ident(n) => out.push(n.clone()),
            Pattern::Wildcard | Pattern::None => {}
            Pattern::Tuple(items) => {
                for i in items {
                    walk(i, out);
                }
            }
            Pattern::Deref(inner) | Pattern::Some(inner) => walk(inner, out),
        }
    }
    walk(pat, &mut out);
    out
}

// ---------------------------------------------------------------------------
// `<iter>.fold(init, |acc, x| body)` lowering on EVM
// ---------------------------------------------------------------------------
//
// The `.fold` builtin already parses (`ExprKind::MethodCall("fold", [init,
// ExprKind::Closure([acc, x], body)])`) and works on the Acki Nacki / native
// Rust targets. On EVM we lower it to an imperative for-loop with an
// accumulator threaded across iterations — the canonical shape for
// bounded numeric iterations like Babylonian sqrt or fixed-point Newton
// refinements:
//
//     T_acc acc = <init>;
//     uint256 _N = <count>;
//     for (uint256 _i = 0; _i < _N; ++_i) {
//         T_var x = <bind: start + _i  OR  vec[_i]>;
//         <body statements>
//         acc = <body value>;
//     }
//     // value of the .fold expression == acc
//
// Supported iterator shapes (sibling of `gen_for_loop`):
//
//   * `ExprKind::Range(start, end)` → loop bound `end - start`, `0` if reversed,
//     binding `uint256 x = start + _i;`
//   * any other expression that resolves to a `Vec<T>`-typed value →
//     loop bound `vec.length`, binding `T x = vec[_i];`
//
// Supported patterns: `Pattern::Ident` and `Pattern::Wildcard` for both
// `acc` and the loop variable. Tuple-destructured patterns
// (`|(a, b), (i, x)|`, used heavily in `multisig.cam` on Acki Nacki) are
// deferred — they would need either a `record` accumulator or first-class
// tuple locals, neither of which Solidity exposes naturally.
//
