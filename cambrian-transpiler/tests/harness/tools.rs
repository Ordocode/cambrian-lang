// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! External-tool checks shared by test binaries.
//!
//! A missing tool lets the caller skip, so a local run without Foundry or Lean
//! still passes. CI jobs that install the tool set its require variable
//! (`CAMBRIAN_REQUIRE_FORGE=1`, or `CAMBRIAN_TEST_LEAN_BUILD=1` /
//! `CAMBRIAN_REQUIRE_LAKE=1` for lake); a missing tool then fails the test,
//! so a green CI run means the tool really ran.
//!
//! ```ignore
//! #[path = "harness/tools.rs"]
//! mod tools;
//! use tools::{has_forge, has_lake};
//! ```

#![allow(dead_code)]

use std::process::Command;

pub fn env_flag(name: &str) -> bool {
    std::env::var(name)
        .ok()
        .is_some_and(|v| matches!(v.as_str(), "1" | "true" | "TRUE" | "yes" | "YES"))
}

pub fn on_path(tool: &str) -> bool {
    Command::new(tool)
        .arg("--version")
        .output()
        .map(|o| o.status.success())
        .unwrap_or(false)
}

fn available(tool: &str, require_vars: &[&str]) -> bool {
    if on_path(tool) {
        return true;
    }
    if let Some(var) = require_vars.iter().find(|v| env_flag(v)) {
        panic!("{tool} is required ({var}=1) but not on PATH");
    }
    eprintln!("{tool} not on PATH; skipping");
    false
}

/// `forge` is on PATH; panics when it is missing under `CAMBRIAN_REQUIRE_FORGE`.
pub fn has_forge() -> bool {
    available("forge", &["CAMBRIAN_REQUIRE_FORGE"])
}

/// `lake` is on PATH; panics when it is missing under `CAMBRIAN_REQUIRE_LAKE`
/// or `CAMBRIAN_TEST_LEAN_BUILD`.
pub fn has_lake() -> bool {
    available("lake", &["CAMBRIAN_REQUIRE_LAKE", "CAMBRIAN_TEST_LEAN_BUILD"])
}
