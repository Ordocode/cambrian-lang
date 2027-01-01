// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! The CLI's validation pipeline for a loaded project, for tests that call a
//! backend directly. Codegen assumes a validated program (C47), so a fixture
//! that skips validation must still pass it.
//!
//! ```ignore
//! #[path = "harness/valid.rs"]
//! mod valid;
//! valid::assert_valid(&project, Target::Lean);
//! ```

#![allow(dead_code)]

use cambrian_transpiler::project::Project;
use cambrian_transpiler::target::Target;
use cambrian_transpiler::validate::{self, LeanSettings, Severity};

/// The error diagnostics the CLI would print for `project` on `target`.
pub fn project_errors(project: &Project, target: Target) -> Vec<String> {
    let mut diags = project.link_diags.clone();
    diags.extend(validate::validate(&project.merged));
    diags.extend(validate::validate_project_config(&project.config));
    diags.extend(validate::check_target_compat_with(
        &project.merged,
        target,
        project.config.resolved_deterministic_addresses(),
        LeanSettings::from_config(&project.config),
    ));
    diags.extend(validate::validate_upgrades(Some(&project.config), &project.merged, target));
    diags.extend(validate::validate_evm_names(Some(&project.config), &project.merged, target));
    diags
        .into_iter()
        .filter(|d| d.severity == Severity::Error)
        .map(|d| format!("{} {}", d.code, d.message))
        .collect()
}

pub fn assert_valid(project: &Project, target: Target) {
    let errors = project_errors(project, target);
    assert!(errors.is_empty(), "fixture does not validate on {target:?}:\n{}", errors.join("\n"));
}
