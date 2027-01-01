// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

#[path = "harness/fixture_exec.rs"]
mod fixture_exec;

use cambrian_transpiler::codegen::{EvmSolidityBackend, OutputBackend};
use cambrian_transpiler::project::Project;
use std::path::PathBuf;

#[test]
fn payable_unit_peer_and_invariant_harness_share_valid_accessors() {
    let project = Project::load(&PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/payable_vector_harness/project.yaml")).unwrap();
    let files = EvmSolidityBackend { deterministic_addresses: true }.gen_project(&project);
    let unit = &files.iter().find(|(p, _)| p.ends_with("PayableVector.t.sol")).unwrap().1;
    assert!(unit.contains("PayableVector(payable(address("), "{unit}");
    assert!(!unit.contains("PayableVector(address("), "{unit}");
    let invariants: Vec<_> = files.iter().filter(|(p, _)| p.contains("Invariant_")).collect();
    assert_eq!(invariants.len(), 2);
    for (_, invariant) in invariants {
        assert!(invariant.contains(".m_itemsLength()"), "{invariant}");
        assert!(!invariant.contains(".m_items().length"), "{invariant}");
        assert!(!invariant.contains("v.m_items.length"), "{invariant}");
        assert!(invariant.contains("vm.assume((index < _"), "{invariant}");
    }
    let product = &files.iter().find(|(p, _)| p.ends_with("_project.sol")).unwrap().1;
    assert!(product.contains("function m_itemsLength() public view returns (uint256)"));
}

#[test]
fn payable_vector_emitted_unit_peer_and_invariant_tests_pass_in_forge() {
    if !fixture_exec::require_forge("payable_vector_harness") {
        return;
    }
    let dir = fixture_exec::scratch_copy("payable_vector_harness", "forge");
    fixture_exec::transpile(&dir, "project.yaml");
    let build = dir.join("build");
    fixture_exec::prepare_forge(&build, "payable_vector_harness", &[]);
    fixture_exec::assert_forge_passes(&build, &["-vv"]);
}
