// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! SMAFD Run #7b residual — PL-F-INV-02 stateful invariant constructor bootstrap.

use std::path::PathBuf;

use cambrian_transpiler::codegen::{LeanBackend, OutputBackend};
use cambrian_transpiler::project::Project;

#[path = "harness/fixture_exec.rs"]
mod fixture_exec;

fn fixture_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/smafd_run7b")
}

fn transpile_spec() -> String {
    let yaml = fixture_dir().join("project.lean.yaml");
    let project = Project::load(&yaml).unwrap_or_else(|e| panic!("load {}: {e}", yaml.display()));
    let entity = project
        .merged
        .entities
        .first()
        .map(|e| e.name.clone())
        .expect("entity");
    let backend = LeanBackend::default();
    let files = backend.gen_project(&project);
    files
        .into_iter()
        .find(|(p, _)| p.ends_with(&format!("{entity}Spec.lean")))
        .map(|(_, c)| c)
        .expect("Spec.lean")
}

fn cp_002_fragment(spec: &str) -> &str {
    let start = spec
        .find("theorem cp_002_stateful_balance_sum_equals_supply")
        .expect("cp_002 theorem");
    let rest = &spec[start..];
    rest.split("namespace")
        .next()
        .unwrap_or(rest)
}

#[test]
fn smafd_plf_inv02_cp002_constructor_bootstrap() {
    let spec = transpile_spec();
    let frag = cp_002_fragment(&spec);
    assert!(
        frag.contains("Routes.constructor w inst { ctx with sender := RehearsalToken.deployer, origin := RehearsalToken.deployer }"),
        "cp_002 must run constructor bootstrap before trace check:\n{frag}"
    );
    assert!(
        frag.contains("sumBalances") && frag.contains("totalSupply"),
        "check must relate sumBalances and totalSupply (no weakening):\n{frag}"
    );
}

/// Scratch copy of the whole project (`scratch_copy` takes the top level only).
fn scratch_project(tag: &str) -> PathBuf {
    let dir = fixture_exec::scratch_copy("smafd_run7b", tag);
    for source in [
        "cambrian-contracts/RehearsalToken.cam",
        "cambrian-contracts/RehearsalToken.invariant.cam",
        "docs/cambrian-spec/RehearsalToken.properties.cam",
    ] {
        std::fs::create_dir_all(dir.join(source).parent().unwrap()).unwrap();
        std::fs::copy(fixture_dir().join(source), dir.join(source)).unwrap();
    }
    dir
}

/// The catalog properties, executed. The Lean leg only states them (`sorry`), so a
/// property that is false as written fails here.
#[test]
fn smafd_run7b_properties_hold_on_foundry() {
    if !fixture_exec::require_forge("SMAFD run7b") {
        return;
    }
    let dir = scratch_project("forge");
    fixture_exec::transpile(&dir, "project.evm.yaml");
    let build = dir.join("build-evm");
    fixture_exec::prepare_forge(&build, "smafd_run7b", &[]);
    let log = fixture_exec::assert_forge_passes(&build, &["--match-path", "test/RehearsalToken.t.sol"]);
    assert!(log.contains("18 passed; 0 failed"), "{log}");
}

#[test]
fn smafd_run7b_lake_build() {
    if !fixture_exec::require_lake("SMAFD run7b") {
        return;
    }
    let dir = scratch_project("lake");
    fixture_exec::transpile(&dir, "project.lean.yaml");
    fixture_exec::assert_lake_builds(&dir.join("build-lean"));
}
