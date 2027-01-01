// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! Plan `lean-scenario-address-distinctness`: generated Lean statements assume
//! the CREATE2 addresses of the instances their scenario deploys differ from
//! zero, from the scenario's address literals and from each other; the
//! generated Foundry test asserts the literal and cross-entity pairs against
//! the factory's predictions, so a premise that is false on EVM is a red test.

#[path = "harness/fixture_exec.rs"]
mod fixture_exec;

use fixture_exec::*;
use std::path::{Path, PathBuf};

const FIXTURE: &str = "lean_scenario_addresses";

fn statement<'a>(spec: &'a str, theorem: &str) -> &'a str {
    let start = spec.find(&format!("theorem {theorem} :")).unwrap_or_else(|| panic!("no theorem {theorem}"));
    let rest = &spec[start..];
    &rest[..rest.find("\n:=").expect("statement end")]
}

#[test]
fn lean_statements_carry_address_premises_where_identities_are_bound() {
    let dir = scratch_copy(FIXTURE, "lean");
    transpile(&dir, "project.lean.yaml");
    let spec = std::fs::read_to_string(dir.join("lean/Cambrian/Generated/BookSpec.lean")).unwrap();
    let s = statement(&spec, "a_literal_account_is_not_an_instance");
    let expected = "  let coin_inst : Coin.Identity := {}\n\
                    \x20 Cambrian.AddressPremise (Coin.address coin_inst) (0 : Cambrian.Address) →\n\
                    \x20 Cambrian.AddressPremise (Coin.address coin_inst) (659918 : Cambrian.Address) →\n\
                    \x20 let w := Cambrian.Generated.World.withCoin w coin_inst (Coin.State.default)\n";
    assert!(s.contains(expected), "coin premises:\n{s}");
    let expected = "  let book_inst : Book.Identity := {}\n\
                    \x20 Cambrian.AddressPremise (Book.address book_inst) (0 : Cambrian.Address) →\n\
                    \x20 Cambrian.AddressPremise (Book.address book_inst) (659918 : Cambrian.Address) →\n\
                    \x20 Cambrian.AddressPremise (Book.address book_inst) (Coin.address coin_inst) →\n";
    assert!(s.contains(expected), "book premises:\n{s}");
    // The body deploys the subject itself: the prefix `inst` gets none.
    assert!(!s.contains("Book.address inst"), "{s}");
    // Each statement states its own literals only.
    let other = statement(&spec, "a_literal_that_is_the_coin_s_address");
    assert!(other.contains("(4660 : Cambrian.Address)") && !other.contains("659918"), "{other}");
}

#[test]
fn same_entity_premises_are_conditional_and_equal_identities_get_none() {
    let src = r#"
entity Vault {
    routes { #[factory_only] constructor() => [] }
    identity m_id: u64
}
test "two vaults" for Vault {
    deploy a = Vault() with { m_id: 1 }
    deploy b = Vault() with { m_id: 2 }
    deploy c = Vault() with { m_id: 1 }
}
"#;
    let dir = std::env::temp_dir().join(format!("cambrian-scenario-addresses-same-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("Vault.cam"), src).unwrap();
    std::fs::write(dir.join("project.yaml"), "name: vaults\ntarget: lean\noutput_dir: lean/\nsources:\n  - Vault.cam\n").unwrap();
    transpile(&dir, "project.yaml");
    let spec = std::fs::read_to_string(dir.join("lean/Cambrian/Generated/VaultSpec.lean")).unwrap();
    let s = statement(&spec, "two_vaults");
    assert!(s.contains("b_inst ≠ a_inst → Cambrian.AddressPremise (Vault.address b_inst) (Vault.address a_inst) →"), "{s}");
    assert!(s.contains("c_inst ≠ b_inst → Cambrian.AddressPremise (Vault.address c_inst) (Vault.address b_inst) →"), "{s}");
    // `c` repeats `a`'s identity: a premise for that pair could be false.
    assert!(!s.contains("(Vault.address c_inst) (Vault.address a_inst)"), "{s}");
}

/// A statement whose goal does not depend on the opaque addresses is still
/// decided: `AddressPremise a b → goal` decides `goal` first.
#[test]
fn premises_keep_address_free_statements_decidable() {
    if !require_lake("address premises and decide") {
        return;
    }
    let dir = scratch_copy(FIXTURE, "decide");
    transpile(&dir, "project.lean.yaml");
    let lean = dir.join("lean");
    assert_lake_builds(&lean);
    let probe = dir.join("Decide.lean");
    std::fs::write(
        &probe,
        "import Cambrian.Generated.BookSpec\n\
         opaque someAddress : Cambrian.Address\n\
         example : Cambrian.AddressPremise someAddress 0 → \
           Cambrian.AddressPremise someAddress (Book.address {}) → 1 + 1 = 2 := by decide\n",
    )
    .unwrap();
    assert_proofs_check(&lean, &probe);
}

#[test]
fn foundry_tests_assert_the_literal_and_cross_entity_pairs() {
    let dir = scratch_copy(FIXTURE, "evm-text");
    transpile(&dir, "project.evm.yaml");
    let t = std::fs::read_to_string(dir.join("evm/test/Book.t.sol")).unwrap();
    for line in [
        "assertTrue(_cambrianFactory.predictCoin() != address(uint160(659918)), \"address premise: Coin vs 659918\");",
        "assertTrue(_cambrianFactory.predictBook() != address(uint160(659918)), \"address premise: Book vs 659918\");",
        "assertTrue(_cambrianFactory.predictBook() != _cambrianFactory.predictCoin(), \"address premise: Book vs Coin\");",
    ] {
        assert!(t.contains(line), "missing `{line}`:\n{t}");
    }
}

/// `0x…` of the `predict<entity>()` return in a `forge test -vvvv` trace.
fn predicted(trace: &str, entity: &str) -> String {
    let call = trace.find(&format!("predict{entity}()")).expect("predict call in trace");
    let ret = &trace[call..];
    let open = ret.find(&format!("{entity}: [0x")).expect("predict return in trace") + entity.len() + 3;
    ret[open..open + 42].to_owned()
}

#[test]
fn a_literal_that_is_an_instance_address_fails_the_foundry_check() {
    if !require_forge("scenario address checks") {
        return;
    }
    let dir = scratch_copy(FIXTURE, "evm");
    transpile(&dir, "project.evm.yaml");
    let build = dir.join("evm");
    prepare_forge(&build, FIXTURE, &[]);
    assert_forge_passes(&build, &["--match-test", "test_a_literal_account_is_not_an_instance"]);
    // The coin's real CREATE2 address depends on its compiled code: read it,
    // then make the scenario's literal that address.
    let (_, trace) = forge_test(&build, &["-vvvv", "--match-test", "test_a_literal_that_is_the_coin_s_address"]);
    let coin = predicted(&trace, "Coin");
    let source = std::fs::read_to_string(dir.join("Scenario.cam")).unwrap();
    let placeholder = "0x0000000000000000000000000000000000001234";
    assert!(source.contains(placeholder));
    std::fs::write(dir.join("Scenario.cam"), source.replace(placeholder, &coin)).unwrap();
    transpile(&dir, "project.evm.yaml");
    assert_forge_fails_with(&build, &["--match-test", "test_a_literal_that_is_the_coin_s_address"], "address premise: Coin vs");
}

#[test]
fn lean_proves_generated_statements_with_their_premises() {
    if !require_lake("scenario address proofs") {
        return;
    }
    let dir = scratch_copy(FIXTURE, "lake");
    transpile(&dir, "project.lean.yaml");
    let lean = dir.join("lean");
    assert_lake_builds(&lean);
    assert_proofs_check(&lean, &dir.join("Proofs.lean"));
}

/// The wave-04 project of `reference-contracts/`, which the public snapshot omits.
fn atomic_batch_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../reference-contracts/wave-04/atomic-batch-settlement")
}

/// The audit's AtomicBatchSettlement sources, unchanged, in a scratch copy.
fn atomic_batch_lean() -> PathBuf {
    let root = atomic_batch_dir();
    let dir = std::env::temp_dir().join(format!("cambrian-atomic-batch-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    for rel in [
        "project.lean.yaml",
        "cambrian-contracts/ERC20.cam",
        "cambrian-contracts/AtomicBatchSettlement.cam",
        "cambrian-contracts/AtomicBatchSettlement.test.cam",
        "docs/cambrian-spec/settlement.properties.cam",
    ] {
        let to = dir.join(rel);
        std::fs::create_dir_all(to.parent().unwrap()).unwrap();
        std::fs::copy(root.join(rel), &to).unwrap_or_else(|e| panic!("copy {rel}: {e}"));
    }
    transpile(&dir, "project.lean.yaml");
    dir.join("reference/lean")
}

#[test]
fn audit_g011_g012_are_proved_as_generated() {
    if !atomic_batch_dir().exists() {
        eprintln!("skipping audit g011/g012: reference-contracts/ is absent (public snapshot)");
        return;
    }
    if !require_lake("audit g011/g012") {
        return;
    }
    let lean = atomic_batch_lean();
    assert_lake_builds(&lean);
    assert_proofs_check(&lean, &fixture_dir(FIXTURE).join("AtomicBatch.lean"));
}
