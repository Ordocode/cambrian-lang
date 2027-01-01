// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

#[path = "harness/fixture_exec.rs"]
mod fixture_exec;

use cambrian_transpiler::codegen::{EvmSolidityBackend, OutputBackend};
use cambrian_transpiler::project::Project;
use std::path::PathBuf;

fn emitted(name: &str) -> String {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/gold_constructor_context/project.evm.yaml");
    let project = Project::load(&path).expect("valid constructor context fixture");
    EvmSolidityBackend { deterministic_addresses: true }.gen_project(&project).into_iter()
        .find(|(p, _)| p.ends_with(name)).expect("generated test file").1
}

#[test]
fn fuzz_constructor_does_not_swallow_rejection_or_sender_context() {
    let code = emitted("ArgumentContext.t.sol");
    let negative = code.split("function testFuzz_constructor_rejection_preserves_fuzz_assertion(").nth(1).unwrap();
    let negative = negative.split("\n    function ").next().unwrap();
    let assertion = negative.find("vm.expectRevert(bytes(\"throw(501)\"))").expect("fuzz constructor assertion retained");
    // The argument is bound before the expectation, then deployed.
    let deployment = negative.find("_cambrianFactory.deployArgumentContext(_cam_init_arg_0_0, 0)").expect("rejected constructor executes");
    assert!(assertion < deployment);
    let positive = code.split("function testFuzz_argument_constructor_preserves_fuzz_sender_and_value(").nth(1).unwrap();
    let positive = positive.split("\n    function ").next().unwrap();
    assert!(positive.contains("vm.startPrank(sender)"));
    assert!(positive.contains("_cambrianFactory.deployArgumentContext(sender, value)"));
}

#[test]
fn negative_constructor_prevents_suite_hoisting() {
    let code = emitted("MixedContext.t.sol");
    let test = code.split("function test_mixed_suite_must_execute_rejected_constructor()").nth(1).unwrap();
    assert!(test.contains("vm.expectRevert(bytes(\"throw(501)\"))"), "{test}");
    assert!(test.contains("_cambrianFactory.deployMixedContext(address(uint160(uint256(0x0000000000000000000000000000000000000000000000000000000000000064))), 0)"), "{test}");
}

#[test]
fn hoisted_constructor_does_not_erase_authored_context() {
    let code = emitted("HoistedContext.t.sol");
    let test = code.split("function test_hoisted_constructor_retains_preceding_context()").nth(1).unwrap();
    let prank = test.find("vm.startPrank(").expect("authored context must remain in test");
    assert!(prank < test.find(".caller()").unwrap(), "{test}");
}

const GUARD: &str = " where seed > 0 : throw 501";

#[test]
fn emitted_suites_and_factory_probe_pass_in_forge() {
    if !fixture_exec::require_forge("gold_constructor_context") {
        return;
    }
    let dir = fixture_exec::scratch_copy("gold_constructor_context", "forge");
    fixture_exec::transpile(&dir, "project.evm.yaml");
    let build = dir.join("build");
    fixture_exec::prepare_forge(&build, "gold_constructor_context", &["FactoryAuthorityProbe.t.sol"]);
    fixture_exec::assert_forge_passes(&build, &["--fuzz-runs", "256", "-vv"]);
}

/// Negative control: without `MixedContext`'s constructor guard its expected-rejection
/// test must fail; a skipped constructor would pass it vacuously.
#[test]
fn missing_constructor_guard_fails_the_mixed_rejection_test() {
    if !fixture_exec::require_forge("gold_constructor_context_negative") {
        return;
    }
    let source = fixture_exec::fixture_text("gold_constructor_context", "Context.cam");
    assert_eq!(source.matches(GUARD).count(), 2);
    let start = source.find("entity MixedContext {").expect("MixedContext entity");
    let end = start + source[start..].find("\n}").expect("MixedContext end");
    let mutated = format!("{}{}{}", &source[..start], source[start..end].replace(GUARD, ""), &source[end..]);
    assert_eq!(mutated.matches(GUARD).count(), 1);

    let dir = fixture_exec::scratch_copy("gold_constructor_context", "negative");
    std::fs::write(dir.join("Context.cam"), mutated).unwrap();
    fixture_exec::transpile(&dir, "project.evm.yaml");
    let build = dir.join("build");
    fixture_exec::prepare_forge(&build, "gold_constructor_context", &[]);
    fixture_exec::assert_forge_fails_with(
        &build,
        &["--match-test", "test_mixed_suite_must_execute_rejected_constructor", "-vv"],
        "next call did not revert",
    );
}
