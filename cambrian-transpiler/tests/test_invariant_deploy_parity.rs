// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! P1 — invariant `deploy { }` harness parity (Lean scoped bootstrap + EVM factory/prank).

#[path = "harness/tools.rs"]
mod tools;
use tools::{has_forge, has_lake};
use std::collections::HashMap;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use cambrian_transpiler::codegen::{EvmSolidityBackend, LeanBackend, OutputBackend};
use cambrian_transpiler::project::Project;

const DEPLOY_HEX: &str =
    "0x0000000000000000000000000000000000000000000000000000000000000d01";
const SENDER_A01_HEX: &str =
    "0x0000000000000000000000000000000000000000000000000000000000000a01";
const SENDER_A02_HEX: &str =
    "0x0000000000000000000000000000000000000000000000000000000000000a02";
const DEPLOY_DEC: &str = "3329"; // Lean literal form for 0xd01

const FOUNDRY_TOML: &str = r#"[profile.default]
src = "src"
out = "out"
libs = ["lib"]
solc_version = "0.8.24"
evm_version = "prague"
optimizer = false
"#;

static OUT_COUNTER: AtomicU64 = AtomicU64::new(0);

fn fixture_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/invariant_deploy_parity")
}

fn unique_out(tag: &str) -> PathBuf {
    let n = OUT_COUNTER.fetch_add(1, Ordering::Relaxed);
    std::env::temp_dir().join(format!(
        "cambrian-inv-deploy-parity-{}-{}-{}",
        tag,
        std::process::id(),
        n
    ))
}

fn load_evm_files() -> HashMap<String, String> {
    let yaml = fixture_dir().join("project.evm.yaml");
    let project = Project::load(&yaml).unwrap_or_else(|e| panic!("load: {e}"));
    EvmSolidityBackend {
        deterministic_addresses: true,
    }
    .gen_project(&project)
    .into_iter()
    .collect()
}

fn load_lean_spec() -> String {
    let yaml = fixture_dir().join("project.lean.yaml");
    let project = Project::load(&yaml).unwrap_or_else(|e| panic!("load: {e}"));
    LeanBackend::default()
        .gen_project(&project)
        .into_iter()
        .find(|(p, _)| p.ends_with("MintTokenSpec.lean"))
        .map(|(_, c)| c)
        .expect("MintTokenSpec.lean")
}

fn invariant_forge_sol(files: &HashMap<String, String>) -> String {
    files
        .iter()
        .find(|(p, _)| p.contains("Invariant_") && p.ends_with(".t.sol"))
        .map(|(_, s)| s.clone())
        .expect("Invariant_*.t.sol")
}

#[test]
fn lean_explicit_deploy_uses_scoped_ctor_ctx() {
    let spec = load_lean_spec();
    let thm = spec
        .split("theorem supply_cap_explicit_deploy")
        .nth(1)
        .expect("invariant theorem");
    assert!(
        thm.contains("Routes.constructor w inst { ctx with sender := ")
            && thm.contains(DEPLOY_DEC),
        "Lean must scope deploy sender into ctor call only (B4):\n{thm}"
    );
    assert!(
        !thm.contains("let ctx := { ctx with sender"),
        "explicit deploy must not rebind outer trace ctx:\n{thm}"
    );
}

#[test]
fn evm_det_factory_and_initialize_use_deploy_not_senders() {
    let files = load_evm_files();
    let sol = invariant_forge_sol(&files);
    assert!(
        sol.contains("new CambrianFactory()"),
        "Tier A invariant setUp must deploy CambrianFactory (U4-4b):\n{sol}"
    );
    assert!(
        sol.contains(&format!("deployMintToken(address(uint160(uint256({DEPLOY_HEX})))")),
        "factory.deploy* ctor arg must come from deploy block (B3), not senders[0]:\n{sol}"
    );
    assert!(
        !sol.contains(".initialize("),
        "factory.deploy* already initializes; setUp must not call .initialize:\n{sol}"
    );
    assert!(
        !sol.contains(&format!("new MintToken(address(uint160(uint256({DEPLOY_HEX})))")),
        "Tier A must not use fake-factory new Entity(deployAddr):\n{sol}"
    );
    assert!(
        sol.contains(&format!("targetSender(address(uint160(uint256({SENDER_A01_HEX})))"))
            && sol.contains(&format!(
                "targetSender(address(uint160(uint256({SENDER_A02_HEX})))"
            )),
        "trace pool must list senders only:\n{sol}"
    );
    assert!(
        !sol.contains(&format!("targetSender(address(uint160(uint256({DEPLOY_HEX})))")),
        "deploy address must not enter targetSender pool:\n{sol}"
    );
}

#[test]
fn forge_invariant_supply_cap_runs_green() {
    if !has_forge() {
        eprintln!("skip forge_invariant_supply_cap_runs_green (forge not on PATH)");
        return;
    }
    let files = load_evm_files();
    let out_dir = unique_out("forge");
    let _ = std::fs::remove_dir_all(&out_dir);
    for (rel, contents) in &files {
        let path = out_dir.join(rel);
        if let Some(parent) = path.parent() {
            std::fs::create_dir_all(parent).expect("mkdir");
        }
        std::fs::write(path, contents).expect("write");
    }
    std::fs::write(out_dir.join("foundry.toml"), FOUNDRY_TOML).expect("foundry.toml");
    cambrian_transpiler::codegen::evm_test_codegen::install_forge_std(&out_dir)
        .unwrap_or_else(|e| panic!("forge-std: {e}"));

    let forge = Command::new("forge")
        .args(["test", "--match-contract", "Invariant_MintToken", "-vv", "--root"])
        .arg(&out_dir)
        .output()
        .expect("forge test");
    let log = format!(
        "stdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&forge.stdout),
        String::from_utf8_lossy(&forge.stderr)
    );
    assert!(forge.status.success(), "forge invariant must pass:\n{log}");
}

// ── Init pins after the constructor ────────────────────────────────────────
//
// Foundry's `setUp` deploys through the factory, then `vm.store`s the
// `init { … }` pins: the constructor runs on fresh storage and a pin wins over
// what it wrote. Lean does the same off the predictable profile.

fn pins_fixture_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/invariant_pins_after_ctor")
}

fn gen_pins_fixture(yaml: &str) -> HashMap<String, String> {
    let yaml = pins_fixture_dir().join(yaml);
    let project = Project::load(&yaml).unwrap_or_else(|e| panic!("load: {e}"));
    if yaml.ends_with("project.lean.yaml") {
        LeanBackend::default().gen_project(&project).into_iter().collect()
    } else {
        EvmSolidityBackend { deterministic_addresses: true }.gen_project(&project).into_iter().collect()
    }
}

fn write_files(out_dir: &std::path::Path, files: &HashMap<String, String>) {
    let _ = std::fs::remove_dir_all(out_dir);
    for (rel, contents) in files {
        let path = out_dir.join(rel);
        if let Some(parent) = path.parent() {
            std::fs::create_dir_all(parent).expect("mkdir");
        }
        std::fs::write(path, contents).expect("write");
    }
}

/// The invariant's statement at `trace = []`, i.e. the world `setUp` leaves.
/// Before the fix the constructor ran over the pins and `m_cap` was 7 here.
const PINS_AT_EMPTY_TRACE: &str = r#"import Lean
import Cambrian.Generated.PinOverSpec
open Lean Meta Elab Term in
elab "at_empty_trace% " n:ident : term => do
  let ci ← getConstInfo (← realizeGlobalConstNoOverload n)
  let .forallE _ ty body _ := ci.type | throwError "not a ∀"
  return body.instantiate1 (mkApp (mkConst ``List.nil [levelZero]) ty.appArg!)
open PinOver.Spec.Invariants.pin_wins_over_the_constructor in
example : at_empty_trace% pin_wins_over_the_constructor := by
  intros
  simp_all [runTrace, cambrian_route_simp, cambrian_member_simp, cambrian_pre_simp, cambrian_except_simp, Cambrian.Generated.World.pinOver, Cambrian.Generated.World.withPinOver, cambrian_bitvec_simp]
"#;

#[test]
fn lean_init_pins_are_written_after_the_constructor() {
    let files = gen_pins_fixture("project.lean.yaml");
    let spec = files
        .iter()
        .find(|(p, _)| p.ends_with("PinOverSpec.lean"))
        .map(|(_, c)| c.as_str())
        .expect("PinOverSpec.lean");
    let start = spec.find("theorem pin_wins_over_the_constructor").expect("theorem");
    let thm = &spec[start..];
    assert!(
        thm.contains("Cambrian.Generated.World.withPinOver Cambrian.Generated.World.default inst PinOver.State.default\n"),
        "the constructor must run on fresh state:\n{thm}"
    );
    let ctor = thm.find("PinOver.Routes.constructor w inst").expect("constructor bootstrap");
    let pins = thm
        .find("let w := Cambrian.Generated.World.withPinOver w inst ({ (Cambrian.Generated.World.pinOver w inst) with m_cap := 5, m_seed := 3 })")
        .unwrap_or_else(|| panic!("pins written over the constructed world:\n{thm}"));
    let run = thm.find("runTrace w inst ctx trace").expect("runTrace");
    assert!(ctor < pins && pins < run, "order must be constructor, pins, trace:\n{thm}");

    if std::env::var("CAMBRIAN_TEST_LEAN_BUILD").is_err() || !has_lake() {
        return;
    }
    let out_dir = unique_out("pins-lean");
    write_files(&out_dir, &files);
    let build = Command::new("lake").arg("build").current_dir(&out_dir).output().expect("lake build");
    assert!(
        build.status.success(),
        "lake build:\n{}{}",
        String::from_utf8_lossy(&build.stdout),
        String::from_utf8_lossy(&build.stderr)
    );
    std::fs::write(out_dir.join("PinsCheck.lean"), PINS_AT_EMPTY_TRACE).expect("check file");
    let check = Command::new("lake")
        .args(["env", "lean", "PinsCheck.lean"])
        .current_dir(&out_dir)
        .output()
        .expect("lake env lean");
    let log = format!("{}{}", String::from_utf8_lossy(&check.stdout), String::from_utf8_lossy(&check.stderr));
    let _ = std::fs::remove_dir_all(&out_dir);
    assert!(check.status.success() && !log.contains("error"), "the pin must win at the empty trace:\n{log}");
}

#[test]
fn forge_init_pins_win_over_the_constructor() {
    if !has_forge() {
        eprintln!("skip forge_init_pins_win_over_the_constructor (forge not on PATH)");
        return;
    }
    let out_dir = unique_out("pins-forge");
    write_files(&out_dir, &gen_pins_fixture("project.evm.yaml"));
    std::fs::write(out_dir.join("foundry.toml"), FOUNDRY_TOML).expect("foundry.toml");
    cambrian_transpiler::codegen::evm_test_codegen::install_forge_std(&out_dir)
        .unwrap_or_else(|e| panic!("forge-std: {e}"));
    let forge = Command::new("forge")
        .args(["test", "--match-contract", "Invariant_PinOver", "-vv", "--root"])
        .arg(&out_dir)
        .output()
        .expect("forge test");
    let log = format!(
        "stdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&forge.stdout),
        String::from_utf8_lossy(&forge.stderr)
    );
    let _ = std::fs::remove_dir_all(&out_dir);
    assert!(forge.status.success() && log.contains("[PASS]"), "forge invariant must pass:\n{log}");
}
