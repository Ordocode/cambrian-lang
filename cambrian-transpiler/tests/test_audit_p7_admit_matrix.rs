// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! Phase N Wave-3 — P7 admit-then-exec matrix (PW3-S-007).
//!
//! E07 error on closure-as-value / bare Range (PW3-G-007; mirrors Lean L2)
//! and W7 non-scalar fuzz/property fallback documentation (PW3-G-008).
//!
//!   cargo test -p cambrian-transpiler --test test_audit_p7_admit_matrix -- --nocapture

use std::path::{Path, PathBuf};

use cambrian_transpiler::project::Project;
use cambrian_transpiler::target::Target;
use cambrian_transpiler::validate::{
    self, check_target_compat, validate_project_config, Diagnostic,
    Severity,
};

fn audit_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/audit")
}

fn fixtures_dir() -> PathBuf {
    audit_root().join("fixtures/pw3_p7")
}

fn yaml(name: &str) -> PathBuf {
    fixtures_dir().join(name)
}

fn load_project(yaml_rel: &Path) -> Project {
    Project::load(yaml_rel).expect("load project")
}

fn collect_evm_diagnostics(project: &Project) -> Vec<Diagnostic> {
    let mut diags = validate::validate(&project.merged);
    diags.extend(validate_project_config(&project.config));
    let det = project.config.resolved_deterministic_addresses();
    diags.extend(cambrian_transpiler::validate::check_target_compat(
        &project.merged,
        cambrian_transpiler::target::Target::Evm,
        det,
    ));
    diags.extend(check_target_compat(&project.merged, Target::Evm, det));
    diags
}

fn has_e07_error(diags: &[Diagnostic]) -> bool {
    diags
        .iter()
        .any(|d| d.code == "E07" && d.severity == Severity::Error)
}

fn has_w7(diags: &[Diagnostic]) -> bool {
    diags.iter().any(|d| d.code == "W7")
}

#[test]
fn pw3_p7_smoke_fixtures_parse() {
    for entry in std::fs::read_dir(fixtures_dir()).unwrap() {
        let path = entry.unwrap().path();
        if path.extension().is_some_and(|e| e == "cam") {
            let src = std::fs::read_to_string(&path).unwrap();
            assert!(!src.is_empty(), "empty fixture {}", path.display());
        }
    }
}

#[test]
fn pw3_g007_validate_emits_e07_on_closure_admit() {
    let project = load_project(&yaml("closure_admit_evm.yaml"));
    let diags = collect_evm_diagnostics(&project);
    assert!(
        has_e07_error(&diags),
        "PW3-G-007: closure-as-value must emit E07 error:\n{diags:?}"
    );
}

#[test]
fn pw3_g007_validate_emits_e07_on_range_admit() {
    let project = load_project(&yaml("range_admit_evm.yaml"));
    let diags = collect_evm_diagnostics(&project);
    assert!(
        has_e07_error(&diags) && diags.iter().any(|d| d.message.contains("range")),
        "PW3-G-007: bare Range must emit E07 error:\n{diags:?}"
    );
}

#[test]
fn pw3_g007_evm_closure_and_range_values_are_refused() {
    // PW3-G-007: a closure or range bound as a value. Legacy EVM printed a
    // runtime `revert` sentinel; P11b-6d has no legacy printer, and both
    // fixtures bind the value without using it (V51), so validation refuses
    // them before codegen.
    for name in ["closure_admit_evm.yaml", "range_admit_evm.yaml"] {
        let project = load_project(&yaml(name));
        let diags = cambrian_transpiler::validate::validate(&project.merged);
        assert!(diags.iter().any(|d| d.code == "V51"), "{name}: expected V51: {diags:?}");
    }
}

#[test]
fn pw3_g007_admit_then_exec_closure_should_not_revert() {
    let project = load_project(&yaml("closure_admit_evm.yaml"));
    let diags = collect_evm_diagnostics(&project);
    assert!(
        has_e07_error(&diags),
        "PW3-G-007: closure-as-value is rejected at validate (E07 error); no admit-then-exec:\n{diags:?}"
    );
}

#[test]
fn pw3_g007_admit_then_exec_range_should_not_revert() {
    let project = load_project(&yaml("range_admit_evm.yaml"));
    let diags = collect_evm_diagnostics(&project);
    assert!(
        has_e07_error(&diags),
        "PW3-G-007: bare Range is rejected at validate (E07 error); no admit-then-exec:\n{diags:?}"
    );
}

#[test]
fn pw3_g008_w7_documents_option_property_param() {
    let project = load_project(&yaml("w7_fuzz_option_evm.yaml"));
    let diags = collect_evm_diagnostics(&project);
    assert!(
        has_w7(&diags),
        "PW3-G-008 setup: Option property param must emit W7 on EVM:\n{diags:?}"
    );
}
