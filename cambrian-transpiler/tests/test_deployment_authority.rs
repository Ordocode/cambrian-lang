// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

#[path = "harness/fixture_exec.rs"]
mod fixture_exec;

use cambrian_transpiler::{ProgramParser, ast, codegen::{EvmSolidityBackend, OutputBackend}, project::Project};
use std::path::PathBuf;

#[test]
fn constructor_authority_is_checked_before_factory_registration() {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/deployment_constructor_parity/project.evm.yaml");
    let project = Project::load(&path).unwrap();
    let files = EvmSolidityBackend { deterministic_addresses: true }.gen_project(&project);
    let sol = &files.iter().find(|(p, _)| p.ends_with("_parity_project.sol")).unwrap().1;
    let factory = sol.split("contract CambrianFactory {").nth(1).unwrap();
    let deploy = factory.split("function deployGuardedChild(").nth(1).unwrap()
        .split("function predictGuardedChild(").next().unwrap();
    let check = deploy.find("require((msg.sender == owner_), \"throw(701)\");")
        .expect("constructor from must authorize the logical caller, not be discarded");
    assert!(check < deploy.find("isDeployed[_predicted] = true").unwrap());
}

#[test]
fn constructor_authority_rejects_mutable_or_caller_selected_principals() {
    for declaration in [
        "m_owner: address {}", // A mutable field is not a namespace authority.
        "identity m_owner: U256", // Nor is a non-address member.
    ] {
        let src = format!("entity Child {{ {declaration} routes {{ #[factory_only] constructor() from m_owner : throw 700 => [] }} }}");
        let mut program = ProgramParser::new().parse(&src).unwrap();
        ast::normalize_program_types(&mut program);
        let diagnostics = cambrian_transpiler::validate::check_evm_target_compat_with(&program, true);
        assert!(diagnostics.iter().any(|d| d.code == "V75"), "{diagnostics:?}");
    }
}

#[test]
fn constructor_entity_authority_is_validated_without_backend_fallbacks() {
    for clause in [
        "from Parent(selected) : throw 700",
        "from Parent(token + 1) : throw 700",
        "from Parent(order) : throw 700",
        "from Parent() : throw 700",
        "from Unknown(token) : throw 700",
        "from token",
    ] {
        let src = format!(r#"
entity Parent {{ identity token: address routes {{ #[factory_only] constructor() => [] }} }}
entity Child {{ identity token: address identity order: U256
    routes {{ #[factory_only] constructor(selected: address) {clause} => [] }} }}
"#);
        let mut program = ProgramParser::new().parse(&src).unwrap();
        ast::normalize_program_types(&mut program);
        let diagnostics = cambrian_transpiler::validate::check_evm_target_compat_with(&program, true);
        assert!(diagnostics.iter().any(|d| d.code == "V75"), "{clause}: {diagnostics:?}");
    }
}

#[test]
fn both_backends_use_identity_bound_entity_authority() {
    use cambrian_transpiler::codegen::LeanBackend;
    let fixture = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/deployment_authority");
    let project = Project::load(&fixture.join("project.evm.yaml")).unwrap();
    let evm = EvmSolidityBackend { deterministic_addresses: true }.gen_project(&project);
    let sol = &evm.iter().find(|(p, _)| p.ends_with("_authority_project.sol")).unwrap().1;
    let factory = sol.split("contract CambrianFactory {").nth(1).unwrap();
    let holding = factory.split("function deployAuthorityHolding(").nth(1).unwrap()
        .split("function predictAuthorityHolding(").next().unwrap();
    assert!(holding.contains("_loadCreationCode(keccak256(\"AuthorityRegistry\"))"));
    assert!(holding.find("throw(712)").unwrap() < holding.find("isDeployed[_predicted] = true").unwrap());
    let project = Project::load(&fixture.join("project.lean.yaml")).unwrap();
    let lean = LeanBackend::default().gen_project(&project);
    let routes = &lean.iter().find(|(p, _)| p.ends_with("AuthorityRegistryRoutes.lean")).unwrap().1;
    let auth = routes.find("deploy_ctx.sender == AuthorityRegistry.address ({ token := id'.token })").unwrap();
    let occupied = routes[auth..].find("90002").unwrap() + auth;
    assert!(auth < occupied);
}

#[test]
fn deployment_authority_probe_passes_in_forge() {
    if !fixture_exec::require_forge("deployment_authority") {
        return;
    }
    let dir = fixture_exec::scratch_copy("deployment_authority", "forge");
    fixture_exec::transpile(&dir, "project.evm.yaml");
    let build = dir.join("build");
    std::fs::copy(dir.join("foundry.toml"), build.join("foundry.toml")).unwrap();
    fixture_exec::prepare_forge(&build, "deployment_authority", &["Authority.t.sol"]);
    fixture_exec::assert_forge_passes(&build, &["--match-contract", "AuthorityTest", "-vv"]);
}

#[test]
fn deployment_authority_lean_lemmas_check() {
    if !fixture_exec::require_lake("deployment_authority") {
        return;
    }
    let dir = fixture_exec::scratch_copy("deployment_authority", "lake");
    fixture_exec::transpile(&dir, "project.lean.yaml");
    let lean = dir.join("lean");
    fixture_exec::assert_lake_builds(&lean);
    fixture_exec::assert_proofs_check(&lean, &dir.join("Authority.lean"));
}
