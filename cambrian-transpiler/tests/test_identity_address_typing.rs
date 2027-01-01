// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

use cambrian_transpiler::codegen::{EvmSolidityBackend, OutputBackend};
use cambrian_transpiler::project::Project;
use std::path::PathBuf;

#[test]
fn deterministic_identity_slots_use_declared_types_in_all_spellings() {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/identity_address_typing/project.yaml");
    let project = Project::load(&path).expect("load identity typing fixture");
    let files = EvmSolidityBackend { deterministic_addresses: true }.gen_project(&project);
    let tests = &files.iter().find(|(p, _)| p.ends_with("IdentityProbe.t.sol")).unwrap().1;
    // The deploy predictions; `address premise` checks predict the same slots again.
    let predictions = tests
        .lines()
        .filter(|l| !l.contains("address premise"))
        .map(|l| l.matches("_cambrianFactory.predictIdentityTarget(address(").count())
        .sum::<usize>();
    assert_eq!(predictions, 3, "{tests}");
    assert!(!tests.contains("predictIdentityTarget(256"), "{tests}");
    let entity = &files.iter().find(|(p, _)| p.ends_with("_identity_address_typing_project.sol")).unwrap().1;
    assert!(!entity.contains("abi.encode(256, 7)"), "identity must not lose its declared type: {entity}");
}

#[test]
fn phased_capture_declaration_and_expression_share_type() {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/identity_address_typing/project.yaml");
    let project = Project::load(&path).unwrap();
    let files = EvmSolidityBackend { deterministic_addresses: true }.gen_project(&project);
    let entity = &files.iter().find(|(p, _)| p.ends_with("_identity_address_typing_project.sol")).unwrap().1;
    assert!(entity.contains("address ownerValue;"), "{entity}");
    assert!(entity.contains("return ownerValue;"), "{entity}");
    assert!(!entity.contains("uint256(ownerValue)"), "{entity}");
    assert_eq!(entity.matches("address ownerValue;").count(), 1, "{entity}");
}

#[test]
fn test_construction_preserves_identity_pins_in_explicit_implicit_and_fuzz_paths() {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/identity_address_typing/project.yaml");
    let project = Project::load(&path).unwrap();
    let files = EvmSolidityBackend { deterministic_addresses: true }.gen_project(&project);
    let tests = &files.iter().find(|(p, _)| p.ends_with("IdentityTarget.t.sol")).unwrap().1;
    assert!(!tests.contains("deployIdentityTarget(address(0)"), "{tests}");
    for suffix in ["0100", "0200", "0300"] {
        assert!(tests.lines().any(|line| line.contains("deployIdentityTarget(") && line.contains(suffix)), "missing {suffix}: {tests}");
    }
}

#[test]
fn occupied_identity_is_rejected_before_factory_registration() {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/identity_address_typing/project.yaml");
    let project = Project::load(&path).unwrap();
    let files = EvmSolidityBackend { deterministic_addresses: true }.gen_project(&project);
    let code = &files.iter().find(|(p, _)| p.ends_with("_identity_address_typing_project.sol")).unwrap().1;
    let deploy = code.split("function deployIdentityTarget(").last().unwrap();
    let guard = deploy.find("require(_predicted.code.length == 0, \"throw(90002)\")").unwrap();
    assert!(guard < deploy.find("isDeployed[_predicted] = true").unwrap());
}
