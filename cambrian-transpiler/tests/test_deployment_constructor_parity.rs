// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

#[path = "harness/fixture_exec.rs"]
mod fixture_exec;

use cambrian_transpiler::codegen::{LeanBackend, OutputBackend};
use cambrian_transpiler::project::Project;
use std::path::PathBuf;

#[test]
fn self_deploy_is_a_constructor_call_not_a_cross_entity_import() {
    let program = cambrian_transpiler::ProgramParser::new().parse(r#"
entity Recursive {
    identity key: U256
    routes {
        #[factory_only]
        constructor() => []
        spawn(next: U256) => [ deploy Recursive(next) ]
    }
}
"#).unwrap();
    let graph = cambrian_transpiler::analysis::ProgramGraphs::build(&program);
    assert_eq!(graph.callees("Recursive", "spawn"), &["constructor"]);
    assert!(graph.send_deps("Recursive").is_empty());
}

#[test]
fn nested_deploy_calls_the_authoritative_constructor_transition() {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/deployment_constructor_parity/project.lean.yaml");
    let project = Project::load(&path).unwrap();
    let files = LeanBackend::default().gen_project(&project);
    let parent = &files.iter().find(|(p, _)| p.ends_with("DeploymentParentRoutes.lean")).unwrap().1;
    assert!(parent.contains("import Cambrian.Generated.GuardedChildRoutes"), "{parent}");
    assert!(parent.contains("GuardedChild.Routes.constructor w_deploy id' deploy_ctx"), "{parent}");
    assert!(!parent.contains("m_seed := seed"), "must not duplicate the constructor transform: {parent}");
    assert!(parent.contains("value := 0#256"), "plain deployment must not inherit incoming value: {parent}");
    let child = &files.iter().find(|(p, _)| p.ends_with("GuardedChildRoutes.lean")).unwrap().1;
    assert!(child.contains("Grandchild.Routes.constructor w_deploy id' deploy_ctx"), "{child}");
}

#[test]
fn nested_deploy_runs_guard_and_rolls_back_in_forge() {
    if !fixture_exec::require_forge("deployment_constructor_parity") {
        return;
    }
    let dir = fixture_exec::scratch_copy("deployment_constructor_parity", "forge");
    fixture_exec::transpile(&dir, "project.evm.yaml");
    let build = dir.join("build");
    fixture_exec::prepare_forge(&build, "deployment_constructor_parity", &["ConstructorParity.t.sol"]);
    fixture_exec::assert_forge_passes(&build, &["--match-contract", "ConstructorParityTest", "-vv"]);
}

/// `ConstructorFixed.lean` proves the executed nested constructor; the `rfl` proofs
/// of the old skipped-constructor behaviour in `ConstructorAudit.lean` must break.
#[test]
fn nested_deploy_lean_executes_constructor() {
    if !fixture_exec::require_lake("deployment_constructor_parity") {
        return;
    }
    let dir = fixture_exec::scratch_copy("deployment_constructor_parity", "lake");
    fixture_exec::transpile(&dir, "project.lean.yaml");
    let lean = dir.join("lean");
    fixture_exec::assert_lake_builds(&lean);
    fixture_exec::assert_proofs_check(&lean, &dir.join("ConstructorFixed.lean"));
    fixture_exec::assert_proofs_rejected(&lean, &dir.join("ConstructorAudit.lean"));
}
