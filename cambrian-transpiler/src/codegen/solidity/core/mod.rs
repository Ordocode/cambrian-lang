// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! Solidity codegen — language-level core (types, expressions, pure fns, iter).

pub(crate) mod alias;
pub(crate) mod checked;
pub mod create2;
pub mod ctx;
pub(crate) mod equality;
pub mod expr;
pub mod iter;
pub mod library;
pub mod option;
pub mod pure;
pub mod scratch;
pub mod state;
pub mod types;
pub mod wrapping;

pub(crate) use ctx::{
    active_ctx, gen_expr_test, reset_active_ctx, set_active_ctx,
};
pub use ctx::EvmCtx;
pub(crate) use scratch::reset_active_scratch;
