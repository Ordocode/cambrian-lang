// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! Cumulative EVM+Lean audit PoC harness (2026-09-25).
//!
//! Tests assert the **desired** semantics. An open finding is a `desired_*` test
//! with `#[ignore = "slice …"]` (run with `-- --ignored` to see it red); the fix
//! slice removes the `ignore`. Assert behaviour (forge values, lake elaboration,
//! validator codes), not emitted strings.
//!
//! Registry: `docs/plans/evm-lean-audit-cumulative-20260925.md`
//! Gate hygiene: `docs/plans/gate-hygiene-cumulative-poc.md`

#[path = "harness/tools.rs"]
mod tools;
use tools::{has_forge, has_lake};
use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use cambrian_transpiler::codegen::{EvmSolidityBackend, LeanBackend, OutputBackend};
use cambrian_transpiler::project::Project;
use cambrian_transpiler::validate::{check_lean_target_compat, validate, Severity};

const FOUNDRY_TOML: &str = r#"[profile.default]
src = "src"
out = "out"
libs = ["lib"]
solc_version = "0.8.24"
evm_version = "prague"
optimizer = false
optimizer_runs = 200
via_ir = false
"#;

static OUT_COUNTER: AtomicU64 = AtomicU64::new(0);

fn env_flag(name: &str) -> bool {
    std::env::var(name)
        .ok()
        .is_some_and(|v| matches!(v.as_str(), "1" | "true" | "TRUE" | "yes" | "YES"))
}

fn require_forge(tag: &str) -> bool {
    if has_forge() {
        return true;
    }
    if env_flag("CAMBRIAN_REQUIRE_FORGE") {
        panic!("{tag}: forge required (set CAMBRIAN_REQUIRE_FORGE=1) but forge not on PATH");
    }
    eprintln!("skipping {tag}: forge not on PATH");
    false
}

fn require_lake(tag: &str) -> bool {
    if has_lake() {
        return true;
    }
    if env_flag("CAMBRIAN_REQUIRE_LEAN") || env_flag("CAMBRIAN_TEST_LEAN_BUILD") {
        panic!("{tag}: lake required but lake not on PATH");
    }
    eprintln!("skipping {tag}: lake not on PATH (set CAMBRIAN_TEST_LEAN_BUILD=1)");
    false
}

fn lean_gate_enabled() -> bool {
    env_flag("CAMBRIAN_TEST_LEAN_BUILD")
}

fn audit_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/audit")
}

fn fixtures_dir() -> PathBuf {
    audit_root().join("fixtures")
}

fn unique_out(tag: &str) -> PathBuf {
    let n = OUT_COUNTER.fetch_add(1, Ordering::Relaxed);
    std::env::temp_dir().join(format!(
        "cambrian-cumul-poc-{}-{}-{}",
        tag,
        std::process::id(),
        n
    ))
}

fn load_yaml(yaml_name: &str) -> Project {
    let yaml = fixtures_dir().join(yaml_name);
    Project::load(&yaml).unwrap_or_else(|e| panic!("load {}: {e}", yaml.display()))
}

/// Diagnostics the CLI reports for `--target evm` on this project.
fn evm_diags(yaml_name: &str) -> Vec<cambrian_transpiler::validate::Diagnostic> {
    let project = load_yaml(yaml_name);
    let det = project.config.deterministic_addresses.unwrap_or(true);
    let mut diags = validate(&project.merged);
    diags.extend(cambrian_transpiler::validate::check_target_compat(
        &project.merged,
        cambrian_transpiler::target::Target::Evm,
        det,
    ));
    diags
}

fn assert_evm_rejects(yaml_name: &str, code: &str, why: &str) {
    let diags = evm_diags(yaml_name);
    assert!(
        diags.iter().any(|d| d.severity == Severity::Error && d.code == code),
        "{why}: expected error {code}\n{diags:#?}"
    );
}

fn transpile_evm_yaml(yaml_name: &str, out_dir: &Path) -> HashMap<String, String> {
    let project = load_yaml(yaml_name);
    let det = project.config.deterministic_addresses.unwrap_or(true);
    let files: HashMap<String, String> = EvmSolidityBackend {
        deterministic_addresses: det,
    }
    .gen_project(&project)
    .into_iter()
    .collect();
    for (rel, contents) in &files {
        let path = out_dir.join(rel);
        if let Some(parent) = path.parent() {
            std::fs::create_dir_all(parent).expect("mkdir");
        }
        std::fs::write(path, contents).expect("write");
    }
    files
}

fn transpile_lean_yaml(yaml_name: &str, out_dir: &Path) -> HashMap<String, String> {
    let project = load_yaml(yaml_name);
    let files: HashMap<String, String> = LeanBackend::default()
        .gen_project(&project)
        .into_iter()
        .collect();
    for (rel, contents) in &files {
        let path = out_dir.join(rel);
        if let Some(parent) = path.parent() {
            std::fs::create_dir_all(parent).expect("mkdir");
        }
        std::fs::write(path, contents).expect("write");
    }
    files
}

fn read_all_src_sol(out_dir: &Path) -> String {
    let src = out_dir.join("src");
    let mut parts = Vec::new();
    if let Ok(entries) = std::fs::read_dir(&src) {
        for entry in entries.flatten() {
            let path = entry.path();
            if path.extension().is_some_and(|e| e == "sol") {
                if let Ok(text) = std::fs::read_to_string(&path) {
                    parts.push(text);
                }
            }
        }
    }
    parts.join("\n")
}

fn read_all_test_sol(out_dir: &Path) -> String {
    let test = out_dir.join("test");
    let mut parts = Vec::new();
    if let Ok(entries) = std::fs::read_dir(&test) {
        for entry in entries.flatten() {
            let path = entry.path();
            if path.extension().is_some_and(|e| e == "sol") {
                if let Ok(text) = std::fs::read_to_string(&path) {
                    parts.push(text);
                }
            }
        }
    }
    parts.join("\n")
}

fn lake_build(dir: &Path) -> (bool, String) {
    let output = Command::new("lake")
        .arg("build")
        .current_dir(dir)
        .output()
        .expect("run lake build");
    let log = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    (output.status.success(), log)
}

fn run_forge_match(out_dir: &Path, forge_file: &str, match_test: &str) -> (bool, String) {
    cambrian_transpiler::codegen::evm_test_codegen::install_forge_std(out_dir)
        .unwrap_or_else(|e| panic!("{e}"));
    if !out_dir.join("foundry.toml").exists() {
        std::fs::write(out_dir.join("foundry.toml"), FOUNDRY_TOML).expect("foundry.toml");
    }
    let test_dir = out_dir.join("test");
    std::fs::create_dir_all(&test_dir).expect("test dir");
    std::fs::copy(
        audit_root().join("forge").join(forge_file),
        test_dir.join(forge_file),
    )
    .expect("copy forge");
    let out = Command::new("forge")
        .args(["test", "--match-test", match_test, "-vv", "--root"])
        .arg(out_dir)
        .output()
        .expect("forge");
    let log = format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    (out.status.success(), log)
}

fn run_forge_build(out_dir: &Path) -> (bool, String) {
    cambrian_transpiler::codegen::evm_test_codegen::install_forge_std(out_dir)
        .unwrap_or_else(|e| panic!("{e}"));
    if !out_dir.join("foundry.toml").exists() {
        std::fs::write(out_dir.join("foundry.toml"), FOUNDRY_TOML).expect("foundry.toml");
    }
    let out = Command::new("forge")
        .args(["build", "--root"])
        .arg(out_dir)
        .output()
        .expect("forge build");
    let log = format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    (out.status.success(), log)
}

fn run_forge_poc(yaml: &str, forge_file: &str, match_test: &str, tag: &str) {
    if !require_forge(tag) {
        return;
    }
    let out = unique_out(tag);
    let _ = std::fs::remove_dir_all(&out);
    std::fs::create_dir_all(&out).expect("mkdir");
    transpile_evm_yaml(yaml, &out);
    let (ok, log) = run_forge_match(&out, forge_file, match_test);
    let _ = std::fs::remove_dir_all(&out);
    assert!(ok, "{tag}: forge test must PASS\n{log}");
}

fn run_forge_poc_build_must_fail(yaml: &str, tag: &str, needle: &str) {
    if !require_forge(tag) {
        return;
    }
    let out = unique_out(tag);
    let _ = std::fs::remove_dir_all(&out);
    std::fs::create_dir_all(&out).expect("mkdir");
    transpile_evm_yaml(yaml, &out);
    let (ok, log) = run_forge_build(&out);
    let _ = std::fs::remove_dir_all(&out);
    assert!(
        !ok && log.contains(needle),
        "{tag}: forge build must FAIL with {needle}\n{log}"
    );
}

fn run_lake_poc_must_fail(yaml: &str, tag: &str, needle: &str) {
    if !lean_gate_enabled() {
        eprintln!("skipping {tag}: set CAMBRIAN_TEST_LEAN_BUILD=1");
        return;
    }
    if !require_lake(tag) {
        return;
    }
    let out = unique_out(tag);
    let _ = std::fs::remove_dir_all(&out);
    std::fs::create_dir_all(&out).expect("mkdir");
    transpile_lean_yaml(yaml, &out);
    let (ok, log) = lake_build(&out);
    let _ = std::fs::remove_dir_all(&out);
    assert!(!ok && log.contains(needle), "{tag}: lake must FAIL\n{log}");
}

fn run_lake_poc_must_pass(yaml: &str, tag: &str) {
    if !lean_gate_enabled() {
        eprintln!("skipping {tag}: set CAMBRIAN_TEST_LEAN_BUILD=1");
        return;
    }
    if !require_lake(tag) {
        return;
    }
    let out = unique_out(tag);
    let _ = std::fs::remove_dir_all(&out);
    std::fs::create_dir_all(&out).expect("mkdir");
    transpile_lean_yaml(yaml, &out);
    let (ok, log) = lake_build(&out);
    let _ = std::fs::remove_dir_all(&out);
    assert!(ok, "{tag}: lake must PASS\n{log}");
}

/// Outcome of one generated forge test: `None` = PASS, `Some(reason)` = FAIL.
type ForgeOutcomes = HashMap<String, Option<String>>;

/// Transpiles `yaml` and runs its *generated* forge suite (no wrapper).
fn run_generated_forge_suite(yaml: &str, tag: &str) -> Option<(ForgeOutcomes, String)> {
    if !require_forge(tag) {
        return None;
    }
    let out = unique_out(tag);
    let _ = std::fs::remove_dir_all(&out);
    std::fs::create_dir_all(&out).expect("mkdir");
    transpile_evm_yaml(yaml, &out);
    cambrian_transpiler::codegen::evm_test_codegen::install_forge_std(&out)
        .unwrap_or_else(|e| panic!("{e}"));
    if !out.join("foundry.toml").exists() {
        std::fs::write(out.join("foundry.toml"), FOUNDRY_TOML).expect("foundry.toml");
    }
    let output = Command::new("forge")
        .args(["test", "-vv", "--root"])
        .arg(&out)
        .output()
        .expect("forge test");
    let _ = std::fs::remove_dir_all(&out);
    let log = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    let mut outcomes = ForgeOutcomes::new();
    for line in log.lines() {
        let line = line.trim();
        let (result, rest) = if let Some(rest) = line.strip_prefix("[PASS] ") {
            (None, rest)
        } else if let Some(rest) = line.strip_prefix("[FAIL: ") {
            let Some((reason, rest)) = rest.split_once("] ") else { continue };
            (Some(reason.to_string()), rest)
        } else {
            continue;
        };
        if let Some((name, _)) = rest.split_once('(') {
            outcomes.insert(name.to_string(), result);
        }
    }
    Some((outcomes, log))
}

/// A Lean file elaborated against a generated project by [`run_lake_checks`].
/// Controls (`must_elaborate: true`) pin that the generated names still exist,
/// so an exploit (`must_elaborate: false`) cannot pass just because of a rename.
struct LeanCheck {
    name: &'static str,
    must_elaborate: bool,
    src: &'static str,
}

fn run_lake_checks(yaml: &str, tag: &str, checks: &[LeanCheck]) {
    if !lean_gate_enabled() {
        eprintln!("skipping {tag}: set CAMBRIAN_TEST_LEAN_BUILD=1");
        return;
    }
    if !require_lake(tag) {
        return;
    }
    let out = unique_out(tag);
    let _ = std::fs::remove_dir_all(&out);
    std::fs::create_dir_all(&out).expect("mkdir");
    transpile_lean_yaml(yaml, &out);
    let (ok, log) = lake_build(&out);
    assert!(ok, "{tag}: generated project must build\n{log}");
    let mut failures = Vec::new();
    for check in checks {
        let file = format!("PocCheck_{}.lean", check.name);
        std::fs::write(out.join(&file), check.src).expect("write check");
        let output = Command::new("lake")
            .args(["env", "lean", &file])
            .current_dir(&out)
            .output()
            .expect("lake env lean");
        if output.status.success() != check.must_elaborate {
            let expected = if check.must_elaborate { "elaborate" } else { "be rejected" };
            failures.push(format!(
                "{} must {expected}\n{}{}",
                check.name,
                String::from_utf8_lossy(&output.stdout),
                String::from_utf8_lossy(&output.stderr)
            ));
        }
    }
    let _ = std::fs::remove_dir_all(&out);
    assert!(failures.is_empty(), "{tag}:\n{}", failures.join("\n---\n"));
}

// ── Registry ───────────────────────────────────────────────────────────────

#[test]
fn poc_registry_all_artifacts_present() {
    let fix = fixtures_dir();
    let notes = fix.join("cumul/NOTES");
    let executable = [
        "cumul_eva01_private_route.yaml",
        "cumul_eva02_receive_from.yaml",
        "cumul_eva03_phased_ctor_empty.yaml",
        "cumul_eva04_init_nested_deploy.yaml",
        "cumul_eva05_init_reserved_name.yaml",
        "cumul_eva06_member_default_order.yaml",
        "cumul_eva07_signed_wrap.yaml",
        "cumul_eva08_named_send_sig.yaml",
        "cumul_eva09_this_self_call.yaml",
        "cumul_eva10_dual_init_route.yaml",
        "cumul_eva13_string_escape.yaml",
        "cumul_eva2_01_option_unwrap.yaml",
        "cumul_eva2_02_assume_true.yaml",
        "cumul_eva2_03_dest_zero.yaml",
        "cumul_eva2_04_none_sentinel.yaml",
        "cumul_eva2_05_wrap_for_pure.yaml",
        "cumul_eva2_06_let_some.yaml",
        "cumul_eva2_08_gen_expr_zero.yaml",
        "cumul_eva2_09_value_if_zero.yaml",
        "cumul_eva2_09_missing_return_paths.yaml",
        "cumul_eva2_09_return_paths_ok.yaml",
        "cumul_eva2_10_partial_matches.yaml",
        "cumul_eva03_phased_identity_only.yaml",
        "cumul_eva03_phased_two_phases.yaml",
        "cumul_eva06_ctor_effect_snapshot.yaml",
        "cumul_eva09_self_forward.yaml",
        "cumul_eva09_self_value.yaml",
        "cumul_run13_deploy_expect.yaml",
        "cumul_run13_foreign_const_dup.yaml",
        "cumul_lean_addr_axiom.yaml",
        "cumul_lean_nested_failure.yaml",
        "cumul_lean_sem03a_inv_vacuous.yaml",
        "cumul_eva2_10_match_default_zero.yaml",
        "cumul_eva2_12_option_int_u64.yaml",
        "cumul_lean_sem01_throw_codes.yaml",
        "cumul_lean_sem03a_inv_ctor.yaml",
        "cumul_lean_sem03c_cross_except.yaml",
        "cumul_lean2_01_value_send_total.yaml",
        "cumul_lean2_02_xor_salt.yaml",
        "cumul_lean_sem04_self_transfer.yaml",
        "cumul_lean_l7_skip_from.yaml",
        "cumul_lean_disp01_opaque.yaml",
        "cumul_x01_phased_atomic.yaml",
    ];
    for y in executable {
        assert!(fix.join(y).is_file(), "missing fixture {y}");
    }
    for id in [
        "EVA-11", "EVA-12", "EVA-14", "EVA-15", "EVA2-11", "EVA2-13", "EVA2-14", "EVA2-15",
        "LEAN-SEM-02", "LEAN-SEM-03b", "LEAN-BOUND-01", "LEAN-COV-01", "LEAN-B16",
        "LEAN-INST-TEST", "LEAN-SRC", "LEAN-DOC-01", "LEAN2-03", "LEAN2-04", "LEAN2-05",
        "DEAD-CODE",
    ] {
        assert!(
            notes.join(format!("{id}.md")).is_file(),
            "missing NOTE {id}.md"
        );
    }
}

// ── EVM forge PoCs ─────────────────────────────────────────────────────────

#[test]
fn poc_eva01_private_route_forge() {
    run_forge_poc(
        "cumul_eva01_private_route.yaml",
        "CumulEva01Private.t.sol",
        "test_DESIRED_EVA01_privateRouteNotCallable",
        "EVA-01",
    );
}

#[test]
fn poc_eva02_receive_from_forge() {
    run_forge_poc(
        "cumul_eva02_receive_from.yaml",
        "CumulEva02ReceiveFrom.t.sol",
        "test_DESIRED_EVA02_strangerReceiveRejected",
        "EVA-02",
    );
}

#[test]
fn desired_low_receive_self_guard_fits_stipend_forge() {
    run_forge_poc(
        "cumul_low_receive_self_stipend.yaml",
        "CumulLowReceiveSelfStipend.t.sol",
        "test_DESIRED_LOW_",
        "LOW-receive-stipend",
    );
}

#[test]
fn desired_eva03_phased_ctor_forge() {
    run_forge_poc(
        "cumul_eva03_phased_ctor_empty.yaml",
        "CumulEva03PhasedCtor.t.sol",
        "test_DESIRED_EVA03_phasedCtorRunsMemberTransforms",
        "EVA-03",
    );
}

#[test]
fn poc_eva04_nested_deploy_forge() {
    run_forge_poc(
        "cumul_eva04_init_nested_deploy.yaml",
        "CumulEva04NestedDeploy.t.sol",
        "test_DESIRED_EVA04_nestedDeployInInitSucceeds",
        "EVA-04",
    );
}

#[test]
fn poc_eva05_init_reserved_name_forge_build_fails() {
    run_forge_poc(
        "cumul_eva05_init_reserved_name.yaml",
        "CumulEva05Reserved.t.sol",
        "test_DESIRED_EVA05_factoryManglesReservedCtorParam",
        "EVA-05",
    );
}

#[test]
fn desired_eva06_member_default_order_forge() {
    run_forge_poc(
        "cumul_eva06_member_default_order.yaml",
        "CumulEva06DefaultOrder.t.sol",
        "test_DESIRED_EVA06_initTransformReadsDefaultBeforeAssign",
        "EVA-06",
    );
}

/// Lean value oracle for the EVA-06 forge test above (m_sum = 0 + 10).
#[test]
fn poc_eva06_member_default_order_lake() {
    run_lake_checks(
        "cumul_eva06_member_default_order.yaml",
        "EVA-06-lake",
        &[
            LeanCheck {
                name: "sum_is_10",
                must_elaborate: true,
                src: "import Cambrian\n\
                      example : ((Acc.Routes.constructor Cambrian.Generated.World.default {} Cambrian.MsgCtx.default 10#256).storage.acc {}).m_sum = 10#256 := by decide\n",
            },
            LeanCheck {
                name: "sum_is_not_15",
                must_elaborate: false,
                src: "import Cambrian\n\
                      example : ((Acc.Routes.constructor Cambrian.Generated.World.default {} Cambrian.MsgCtx.default 10#256).storage.acc {}).m_sum = 15#256 := by decide\n",
            },
        ],
    );
}

#[test]
fn desired_eva06_ctor_effect_snapshot_forge() {
    run_forge_poc(
        "cumul_eva06_ctor_effect_snapshot.yaml",
        "CumulEva06EffectSnapshot.t.sol",
        "test_DESIRED_EVA06_",
        "EVA-06-effect-snapshot",
    );
}

#[test]
fn desired_eva03_phased_identity_only_forge() {
    run_forge_poc(
        "cumul_eva03_phased_identity_only.yaml",
        "CumulEva03PhasedIdentityOnly.t.sol",
        "test_DESIRED_EVA03_",
        "EVA-03-identity-only",
    );
}

#[test]
fn desired_eva03_phased_two_phases_forge() {
    run_forge_poc(
        "cumul_eva03_phased_two_phases.yaml",
        "CumulEva03PhasedTwoPhases.t.sol",
        "test_DESIRED_EVA03_",
        "EVA-03-two-phases",
    );
}

#[test]
fn desired_eva09_self_forward_forge() {
    run_forge_poc(
        "cumul_eva09_self_forward.yaml",
        "CumulEva09SelfForward.t.sol",
        "test_DESIRED_EVA09_",
        "EVA-09-self-forward",
    );
}

#[test]
fn desired_eva09_self_value_forge_build() {
    if !require_forge("EVA-09-self-value") {
        return;
    }
    let out = unique_out("eva09-self-value");
    transpile_evm_yaml("cumul_eva09_self_value.yaml", &out);
    let (ok, log) = run_forge_build(&out);
    let _ = std::fs::remove_dir_all(&out);
    assert!(ok, "EVA-09: value self-send to private route must compile\n{log}");
}

#[test]
fn desired_run13_deploy_expect_forge() {
    let Some((outcomes, log)) =
        run_generated_forge_suite("cumul_run13_deploy_expect.yaml", "Run13-deploy-expect")
    else {
        return;
    };
    let mut problems = Vec::new();
    for (name, outcome) in &outcomes {
        if name.starts_with("test_WRONG_") {
            match outcome {
                Some(reason) if reason.contains("42") => {}
                Some(reason) => problems.push(format!(
                    "{name}: must fail on the `expect state` assertion (42), failed with: {reason}"
                )),
                None => problems.push(format!("{name}: false `expect state` was not emitted")),
            }
        } else if name.starts_with("test_RIGHT_") && outcome.is_some() {
            problems.push(format!("{name}: true `expect state` must pass: {outcome:?}"));
        }
    }
    assert!(
        outcomes.keys().filter(|n| n.starts_with("test_")).count() == 4,
        "Run13: expected 4 generated tests\n{log}"
    );
    assert!(problems.is_empty(), "Run13:\n{}\n{log}", problems.join("\n"));
}

#[test]
fn desired_run13_foreign_const_dup_forge_build() {
    if !require_forge("Run13-foreign-const") {
        return;
    }
    let out = unique_out("run13-foreign-const");
    transpile_evm_yaml("cumul_run13_foreign_const_dup.yaml", &out);
    let (ok, log) = run_forge_build(&out);
    let _ = std::fs::remove_dir_all(&out);
    assert!(ok, "Run13: foreign consts used by two entities and a test must compile\n{log}");
}

#[test]
fn poc_eva09_self_call_forge() {
    run_forge_poc(
        "cumul_eva09_this_self_call.yaml",
        "CumulEva09SelfCall.t.sol",
        "test_DESIRED_EVA09_selfCallSenderIsThis",
        "EVA-09",
    );
}

#[test]
fn poc_eva2_01_unwrap_rejected_e28() {
    assert_evm_rejects(
        "cumul_eva2_01_option_unwrap.yaml",
        "E28",
        "EVA2-01: `.unwrap()` has no Lean lowering; EVM must reject it rather than lower it",
    );
}

#[test]
fn poc_eva08_untyped_named_send_rejected_v23() {
    assert_evm_rejects(
        "cumul_eva08_named_send_sig.yaml",
        "V23",
        "EVA-08: named send to an untyped `address` cannot know the callee signature",
    );
}

#[test]
fn poc_eva2_03_untyped_named_send_rejected_v23() {
    assert_evm_rejects(
        "cumul_eva2_03_dest_zero.yaml",
        "V23",
        "EVA2-03: named send to an untyped `address` destination must be rejected",
    );
}

#[test]
fn poc_eva2_04_none_sentinel_forge() {
    run_forge_poc(
        "cumul_eva2_04_none_sentinel.yaml",
        "CumulEva2_04None.t.sol",
        "test_DESIRED_EVA2_04_someZeroNotConfusedWithNone",
        "EVA2-04",
    );
}

// ── EVM codegen / build PoCs ───────────────────────────────────────────────

#[test]
fn poc_eva01_private_emits_internal() {
    let out = unique_out("eva01-codegen");
    transpile_evm_yaml("cumul_eva01_private_route.yaml", &out);
    let sol = read_all_src_sol(&out);
    let _ = std::fs::remove_dir_all(&out);
    assert!(
        sol.contains("function _credit(") && sol.contains("internal"),
        "EVA-01: private route must lower to internal _credit"
    );
    assert!(
        !sol.contains("function credit(") && !sol.contains("public credit"),
        "EVA-01: private route must not stay externally callable"
    );
}

#[test]
fn poc_eva07_signed_wrap_forge_build() {
    if !require_forge("EVA-07") {
        return;
    }
    let out = unique_out("eva07");
    transpile_evm_yaml("cumul_eva07_signed_wrap.yaml", &out);
    let sol = read_all_src_sol(&out);
    let (ok, log) = run_forge_build(&out);
    let _ = std::fs::remove_dir_all(&out);
    assert!(
        sol.contains("_wadd_int8") && ok,
        "EVA-07: signed i8 +% must use width-specific wrap helper; forge build must PASS\n{log}"
    );
}

#[test]
fn desired_eva2_02_unlowerable_assume_rejected_x01() {
    assert_evm_rejects(
        "cumul_eva2_02_assume_true.yaml",
        "X01",
        "EVA2-02 / M7: unlowerable property `assume` is a validator error, not vm.assume(false)",
    );
}

#[test]
fn poc_eva2_05_wrap_for_pure_build() {
    if !require_forge("EVA2-05") {
        return;
    }
    let out = unique_out("eva2-05");
    transpile_evm_yaml("cumul_eva2_05_wrap_for_pure.yaml", &out);
    let sol = read_all_src_sol(&out);
    let (ok, log) = run_forge_build(&out);
    let _ = std::fs::remove_dir_all(&out);
    assert!(
        sol.contains("function _wadd(uint256 a, uint256 b) pure")
            && !sol.contains("internal pure returns (uint256) { unchecked")
            && ok,
        "EVA2-05: pure fn +% must call the file-scope wrap helper; forge build PASS\n{log}"
    );
}

#[test]
fn poc_eva2_06_let_some_revert_stub() {
    let out = unique_out("eva2-06");
    transpile_evm_yaml("cumul_eva2_06_let_some.yaml", &out);
    let sol = read_all_src_sol(&out);
    let _ = std::fs::remove_dir_all(&out);
    assert!(
        sol.contains("require(opt.tag == Option_uint256_Tag.Some")
            && sol.contains("x = opt.some_0"),
        "EVA2-06: let some must tag-check and bind some_0"
    );
}

#[test]
fn poc_eva2_08_gen_expr_zero_codegen() {
    let out = unique_out("eva2-08");
    transpile_evm_yaml("cumul_eva2_08_gen_expr_zero.yaml", &out);
    let sol = read_all_src_sol(&out);
    let _ = std::fs::remove_dir_all(&out);
    assert!(
        (sol.contains("return (m_v)") || sol.contains("return m_v"))
            && !sol.contains("[unlowered-value]"),
        "EVA2-08: member read must lower without silent 0 fallback marker"
    );
}

/// Routes declaring `-> T` whose body has a path that ends without `return` or
/// `throw` (on EVM that path silently returns the zero value).
const EVA2_09_MISSING_RETURN: &[(&str, &[&str])] = &[
    ("cumul_eva2_09_value_if_zero.yaml", &["pick"]),
    (
        "cumul_eva2_09_missing_return_paths.yaml",
        &["nestedMissing", "elseIfMissing", "guardOnly"],
    ),
];

#[test]
fn desired_eva2_09_missing_return_path_rejected() {
    for (yaml, routes) in EVA2_09_MISSING_RETURN {
        let diags = validate(&load_yaml(yaml).merged);
        for route in *routes {
            assert!(
                diags.iter().any(|d| d.severity == Severity::Error
                    && d.code == "V67"
                    && d.message.contains(&format!("'{route}'"))),
                "EVA2-09: {yaml}: route '{route}' can fall off the end without a return; \
                 V67 must reject it\n{diags:#?}"
            );
        }
    }
}

#[test]
fn poc_eva2_09_return_paths_ok_validate() {
    let diags = validate(&load_yaml("cumul_eva2_09_return_paths_ok.yaml").merged);
    let errors: Vec<_> = diags
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .collect();
    assert!(
        errors.is_empty(),
        "EVA2-09: guards and fully-returning if/else chains must stay valid\n{errors:#?}"
    );
}

#[test]
fn desired_eva2_09_return_paths_forge() {
    run_forge_poc(
        "cumul_eva2_09_return_paths_ok.yaml",
        "CumulEva2_09ReturnPaths.t.sol",
        "test_DESIRED_EVA2_09_",
        "EVA2-09-return-paths",
    );
}

#[test]
fn desired_eva2_10_match_default_zero_rejected_v66() {
    // `A` names a variant of `t: Tag` (M4 rule), so the match misses `Tag::B`.
    assert_evm_rejects(
        "cumul_eva2_10_match_default_zero.yaml",
        "V66",
        "EVA2-10 / M4: bare `A` arm is a variant; the match is non-exhaustive",
    );
}

#[test]
fn desired_m4_bare_variant_arm_forge() {
    let Some((outcomes, log)) =
        run_generated_forge_suite("cumul_m4_match_bare_variant.yaml", "M4-bare-variant")
    else {
        return;
    };
    let tests: Vec<_> = outcomes.iter().filter(|(n, _)| n.starts_with("test_")).collect();
    assert_eq!(tests.len(), 6, "M4: expected 6 generated tests\n{log}");
    let failed: Vec<_> = tests.iter().filter(|(_, o)| o.is_some()).collect();
    assert!(failed.is_empty(), "M4: EVM match lowering disagrees with the rule: {failed:?}\n{log}");
}

#[test]
fn desired_low_option_subject_evaluated_once() {
    let out = unique_out("low-option-once");
    transpile_evm_yaml("cumul_low_option_subject_once.yaml", &out);
    let sol = read_all_src_sol(&out);
    let _ = std::fs::remove_dir_all(&out);
    assert_eq!(
        sol.matches("pick(x)").count(),
        2,
        "`let some` and the Option `match` must each call pick(x) exactly once\n{sol}"
    );
}

#[test]
fn desired_low_option_subject_once_forge() {
    let Some((outcomes, log)) =
        run_generated_forge_suite("cumul_low_option_subject_once.yaml", "low-option-once")
    else {
        return;
    };
    let tests: Vec<_> = outcomes.iter().filter(|(n, _)| n.starts_with("test_")).collect();
    assert_eq!(tests.len(), 4, "expected 4 generated tests\n{log}");
    let failed: Vec<_> = tests.iter().filter(|(_, o)| o.is_some()).collect();
    assert!(failed.is_empty(), "{failed:?}\n{log}");
}

fn sol_test_fn_body<'a>(sol: &'a str, fn_name: &str) -> &'a str {
    let start = sol
        .find(&format!("function {fn_name}("))
        .unwrap_or_else(|| panic!("missing {fn_name}:\n{sol}"));
    let rest = &sol[start..];
    &rest[..rest.find("\n    }\n").unwrap_or(rest.len())]
}

fn assert_expect_revert_before(body: &str, code: u32, call_needle: &str) {
    let revert = format!("vm.expectRevert(bytes(\"throw({code})\"));");
    let r = body.find(&revert).unwrap_or_else(|| panic!("missing {revert}:\n{body}"));
    let next_call = body[r + revert.len()..]
        .lines()
        .map(str::trim)
        .find(|l| !l.is_empty() && !l.starts_with("vm."))
        .unwrap_or("");
    assert!(
        next_call.contains(call_needle),
        "first call after {revert} must be `{call_needle}`, got `{next_call}`:\n{body}"
    );
}

#[test]
fn desired_ctor_hoist_platform_throw_forge() {
    let Some((outcomes, log)) =
        run_generated_forge_suite("cumul_ctor_hoist_hoist.yaml", "ctor-hoist")
    else {
        return;
    };
    let tests: Vec<_> = outcomes.iter().filter(|(n, _)| n.starts_with("test")).collect();
    assert_eq!(tests.len(), 7, "expected 7 generated tests\n{log}");
    let failed: Vec<_> = tests.iter().filter(|(_, o)| o.is_some()).collect();
    assert!(failed.is_empty(), "{failed:?}\n{log}");
}

#[test]
fn desired_ctor_hoist_platform_throw_nohoist_forge() {
    let Some((outcomes, log)) =
        run_generated_forge_suite("cumul_ctor_hoist_nohoist.yaml", "ctor-nohoist")
    else {
        return;
    };
    let tests: Vec<_> = outcomes.iter().filter(|(n, _)| n.starts_with("test")).collect();
    assert_eq!(tests.len(), 9, "expected 8 tests + 1 fuzz\n{log}");
    let failed: Vec<_> = tests.iter().filter(|(_, o)| o.is_some()).collect();
    assert!(failed.is_empty(), "{failed:?}\n{log}");
}

#[test]
fn desired_ctor_hoist_fresh_slot_user_throw_forge() {
    let Some((outcomes, log)) =
        run_generated_forge_suite("cumul_ctor_hoist_freshslot.yaml", "ctor-freshslot")
    else {
        return;
    };
    let tests: Vec<_> = outcomes.iter().filter(|(n, _)| n.starts_with("test")).collect();
    assert_eq!(tests.len(), 8, "expected 7 shared + zero-cap test\n{log}");
    let failed: Vec<_> = tests.iter().filter(|(_, o)| o.is_some()).collect();
    assert!(failed.is_empty(), "{failed:?}\n{log}");
}

#[test]
fn desired_ctor_hoist_codegen_not_vacuous() {
    let out = unique_out("ctor-hoist-codegen");
    let _ = std::fs::remove_dir_all(&out);
    std::fs::create_dir_all(&out).expect("mkdir");
    let sol = |yaml: &str| {
        transpile_evm_yaml(yaml, &out)
            .remove("test/Vault.t.sol")
            .expect("Vault.t.sol")
    };
    let hoisted = sol("cumul_ctor_hoist_hoist.yaml");
    let flat = sol("cumul_ctor_hoist_nohoist.yaml");
    let vacuity = sol("cumul_ctor_hoist_vacuity.yaml");
    let freshslot = sol("cumul_ctor_hoist_freshslot.yaml");
    let _ = std::fs::remove_dir_all(&out);

    assert!(
        sol_test_fn_body(&hoisted, "setUp").contains("deployVault("),
        "fixture must hoist the shared ctor into setUp:\n{hoisted}"
    );
    for (name, s) in [("nohoist", &flat), ("vacuity", &vacuity), ("freshslot", &freshslot)] {
        assert!(
            !sol_test_fn_body(s, "setUp").contains("deployVault("),
            "{name} fixture must not hoist:\n{s}"
        );
    }

    // A first init call expecting a throw other than FactoryUnauthorized is a
    // fresh bootstrap deploy, never elided.
    let first = sol_test_fn_body(&vacuity, "test_first_init_expects_already_initialized");
    assert_expect_revert_before(first, 90004, "deployVault(");
    let zero = sol_test_fn_body(&freshslot, "test_zero_cap_cannot_be_built");
    assert_expect_revert_before(zero, 7, "deployVault(");

    let pred = sol_test_fn_body(&hoisted, "test_boot_pred");
    assert!(
        pred.contains("assertTrue((_vault.m_cap() == 100)"),
        "predicate after an elided ctor must be checked:\n{pred}"
    );

    for sol in [&hoisted, &flat] {
        assert_expect_revert_before(sol_test_fn_body(sol, "test_unauthorized_deploy"), 90001, "deployVault(");
        let computed = sol_test_fn_body(sol, "test_unauthorized_computed_arg");
        assert_expect_revert_before(computed, 90001, "deployVault(0, _cam_init_arg_");
        assert!(
            computed.find("predictPeer()").unwrap() < computed.find("vm.expectRevert").unwrap(),
            "computed ctor args must be evaluated before vm.expectRevert:\n{computed}"
        );
        for name in ["test_reinit", "test_reinit_after_state"] {
            assert_expect_revert_before(sol_test_fn_body(sol, name), 90004, "_vault.initialize(");
        }
        let deployed = sol_test_fn_body(sol, "test_reinit_deployed_instance");
        assert_expect_revert_before(deployed, 90004, ".initialize(");
        assert!(!deployed.contains("_vault.initialize("), "re-init must target the deployed `v`:\n{deployed}");
    }
    let fuzz_start = flat.find("function testFuzz_reinit_fuzz").expect("fuzz fn");
    assert_expect_revert_before(&flat[fuzz_start..], 90004, "_vault.initialize(");
}

#[test]
fn desired_low_pure_none_branch_and_public_call_forge() {
    let Some((outcomes, log)) =
        run_generated_forge_suite("cumul_low_pure_none_branch.yaml", "low-none-branch")
    else {
        return;
    };
    let tests: Vec<_> = outcomes.iter().filter(|(n, _)| n.starts_with("test_")).collect();
    assert_eq!(tests.len(), 2, "expected 2 generated tests\n{log}");
    let failed: Vec<_> = tests.iter().filter(|(_, o)| o.is_some()).collect();
    assert!(failed.is_empty(), "{failed:?}\n{log}");
}

const M4_LEAN_PARITY: &str = "import Cambrian.Generated.MatchParityRoutes
open Cambrian.Generated.Types
abbrev s0 := MatchParity.State.default
abbrev c0 := Cambrian.MsgCtx.default
abbrev b0 := Cambrian.BlockEnv.default
abbrev w0 (s : MatchParity.State) := Cambrian.Generated.World.withMatchParity Cambrian.Generated.World.default {} s
example : (MatchParity.Routes.classify (w0 s0) {} c0 Tag.a).2 = 1 := by decide
example : (MatchParity.Routes.classify (w0 s0) {} c0 Tag.b).2 = 2 := by decide
example : (MatchParity.Routes.classify (w0 s0) {} c0 Tag.c).2 = 3 := by decide
example : MatchParity.Members.M_m_tag.setTag s0 c0 b0 {} Tag.b = Tag.c := by decide
example : MatchParity.Members.M_m_tag.setTag s0 c0 b0 {} Tag.a = Tag.a := by decide
example : (MatchParity.Routes.readTag (w0 { s0 with m_tag := Tag.c }) {} c0).2 = 30 := by decide
example : (MatchParity.Routes.readTag (w0 { s0 with m_tag := Tag.a }) {} c0).2 = 40 := by decide
example : (MatchParity.Routes.bump (w0 s0) {} c0 41).2 = 42 := by decide
example : (MatchParity.Routes.bump (w0 s0) {} c0 0).2 = 100 := by decide
";

#[test]
fn desired_m4_bare_variant_arm_lake() {
    run_lake_checks(
        "cumul_m4_match_bare_variant.yaml",
        "M4-bare-variant",
        &[
            LeanCheck { name: "parity_with_forge", must_elaborate: true, src: M4_LEAN_PARITY },
            LeanCheck {
                name: "b_is_not_caught_by_a",
                must_elaborate: false,
                src: "import Cambrian.Generated.MatchParityRoutes
open Cambrian.Generated.Types
example : (MatchParity.Routes.classify (Cambrian.Generated.World.withMatchParity Cambrian.Generated.World.default {} MatchParity.State.default) {} Cambrian.MsgCtx.default Tag.b).2 = 1 := by
  decide
",
            },
        ],
    );
}

#[test]
fn desired_eva2_10_partial_match_rejected() {
    let diags = validate(&load_yaml("cumul_eva2_10_partial_matches.yaml").merged);
    for name in ["letEnum", "letInt", "letBool", "letOption", "pureEnum"] {
        assert!(
            diags.iter().any(|d| d.severity == Severity::Error
                && d.code == "V66"
                && d.message.contains(&format!("'{name}'"))),
            "EVA2-10: partial match in '{name}' silently yields 0 on EVM; V66 must reject it\n{diags:#?}"
        );
    }
}

#[test]
fn poc_eva2_12_option_int_u64_codegen() {
    let out = unique_out("eva2-12");
    transpile_evm_yaml("cumul_eva2_12_option_int_u64.yaml", &out);
    let sol = read_all_src_sol(&out);
    let _ = std::fs::remove_dir_all(&out);
    assert!(
        sol.contains("Option_uint64") && sol.contains("m_opt"),
        "EVA2-12: Option<u64> member must emit Option_uint64\n{sol}"
    );
    assert!(
        !sol.contains("Option_uint256"),
        "EVA2-12: must not widen Option<u64> to Option_uint256\n{sol}"
    );
}

#[test]
fn poc_eva09_self_call_codegen() {
    let out = unique_out("eva09-codegen");
    transpile_evm_yaml("cumul_eva09_this_self_call.yaml", &out);
    let sol = read_all_src_sol(&out);
    let _ = std::fs::remove_dir_all(&out);
    assert!(
        sol.contains("_camSelfCall_inner(0)")
            && sol.contains("this._camSelf_inner{value: _camValue}()")
            && sol.contains("function _inner() internal"),
        "EVA-09: same-entity send must use Solidity-style self-call: {sol}"
    );
    assert!(
        sol.contains("function _camSelf_inner() external payable")
            && sol.contains("msg.sender == address(this) && _camFlag == 1"),
        "EVA-09: wrapper must be payable and gated by the transient self-call flag: {sol}"
    );
    assert!(
        !sol.contains("predictSelfCall().inner"),
        "EVA-09: must not route self-send via factory predict"
    );
}

#[test]
fn poc_eva10_dual_init_validate_rejects_v71() {
    let project = load_yaml("cumul_eva10_dual_init_route.yaml");
    let diags = validate(&project.merged);
    assert!(
        diags.iter().any(|d| d.code == "V71"),
        "EVA-10: dual init-route must be rejected by V71"
    );
}

#[test]
fn poc_eva13_string_escape_emission_path() {
    // Since P11b-6f string literals print only through the checked printer.
    let frag = std::fs::read_to_string(
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("src/codegen/solidity/core/checked.rs"),
    )
    .expect("checked.rs");
    assert!(
        frag.contains("TExprKind::Str(s) => solidity_string_literal(s)"),
        "EVA-13: string literals must be re-escaped by solidity_string_literal"
    );
}

// ── Lean PoCs ──────────────────────────────────────────────────────────────

#[test]
fn poc_lean_sem01_transfer_throw_code_ssot() {
    let out = unique_out("lean-sem01");
    let lean = transpile_lean_yaml("cumul_lean_sem01_throw_codes.yaml", &out);
    let pay_routes = lean
        .into_iter()
        .find(|(p, _)| p.ends_with("WalletRoutes.lean"))
        .map(|(_, c)| c)
        .expect("WalletRoutes.lean");
    assert!(
        pay_routes.contains("WorldState.transferThrowCode e"),
        "LEAN-SEM-01: raw transfer must use transferThrowCode SSOT"
    );
    assert!(
        !pay_routes.contains("ThrowCode.ofNat 90"),
        "LEAN-SEM-01: legacy hardcoded 90 must be gone"
    );
    if lean_gate_enabled() {
        let (ok, log) = lake_build(&out);
        assert!(ok, "LEAN-SEM-01 lake build\n{log}");
    }
    let _ = std::fs::remove_dir_all(&out);
}

#[test]
fn lean_identity_unsupported_types_are_diagnosed() {
    use cambrian_transpiler::ast::Type;
    for ty in [
        Type::Simple("String".into()),
        Type::Simple("Missing".into()),
        Type::Tuple(vec![Type::Simple("u64".into())]),
        Type::Generic("Vec".into(), vec![Type::Simple("u64".into())]),
    ] {
        let mut program = load_yaml("cumul_lean_addr_axiom.yaml").merged;
        program.entities[0].members[0].ty = ty.clone();
        let ds = cambrian_transpiler::validate::check_target_compat(
            &program, cambrian_transpiler::target::Target::Lean, true);
        assert!(ds.iter().any(|d| d.code == "L17" && d.severity == Severity::Error), "{ty:?}: {ds:?}");
    }
    let mut program = load_yaml("cumul_lean_addr_axiom.yaml").merged;
    program.enums[0].variants[0].fields.push(Type::Simple("u64".into()));
    assert!(check_lean_target_compat(&program).iter().any(|d| d.code == "L17"));
}

#[test]
fn lean_identity_aliases_and_local_shadowing_are_classified() {
    use cambrian_transpiler::analysis::identity_encoding::{identity_encoding, IdentityEncoding};
    use cambrian_transpiler::ast::{Record, Type, TypeAlias};
    let mut program = load_yaml("cumul_lean_addr_axiom.yaml").merged;
    let mut entity = program.entities[0].clone();
    program.type_aliases.push(TypeAlias { name: "Key".into(), ty: Type::Simple("U256".into()), span: entity.span.clone() });
    entity.type_aliases.push(TypeAlias { name: "Key".into(), ty: Type::Simple("bool".into()), span: entity.span.clone() });
    assert!(matches!(identity_encoding(&program, &entity, &Type::Simple("Key".into())), Ok(IdentityEncoding::Boolean)));
    entity.type_aliases[0].ty = Type::Simple("Key".into());
    assert!(identity_encoding(&program, &entity, &Type::Simple("Key".into())).unwrap_err().contains("cyclic"));
    entity.records.push(Record { name: "Side".into(), fields: vec![], span: entity.span.clone() });
    assert!(identity_encoding(&program, &entity, &Type::Simple("Side".into())).is_err());
}

const LEAN_ADDR_CONTROL: &str = "import Cambrian.Generated.Pair
import Cambrian.Generated.Book
open Cambrian.Generated.Types
#check @Pair.address
#check @Book.address
example : Pair.identityFields ⟨1#256, 2#256⟩ ≠ Pair.identityFields ⟨2#256, 1#256⟩ := by decide
example : Pair.identityFields ⟨(1#256) <<< 64, 0#256⟩ ≠ Pair.identityFields ⟨0#256, 1#256⟩ := by decide
example : (⟨(1#256) <<< 64, 0#256⟩ : Pair.Identity) ≠ ⟨0#256, 1#256⟩ := by decide
example : Book.identityFields ⟨Side.buy, 0#64⟩ ≠ Book.identityFields ⟨Side.sell, 0#64⟩ := by decide
example : (⟨Side.buy, 0#64⟩ : Book.Identity) ≠ ⟨Side.sell, 0#64⟩ := by decide
#check (Pair.addressCollisionFree : Prop)
#check (Book.addressCollisionFree : Prop)
";

#[test]
fn lean_identity_old_forced_collisions_are_rejected() {
    run_lake_checks("cumul_lean_addr_axiom.yaml", "IDENTITY-collisions", &[
        LeanCheck { name: "control", must_elaborate: true,
            src: "import Cambrian.Generated.Pair\nimport Cambrian.Generated.Book\n#check @Pair.address\n#check @Book.address\n" },
        LeanCheck { name: "tuple_collision", must_elaborate: false,
            src: "import Cambrian.Generated.Pair\nexample : Pair.address ⟨(1#256) <<< 64, 0#256⟩ = Pair.address ⟨0#256, 1#256⟩ := by unfold Pair.address; congr 1\n" },
        LeanCheck { name: "enum_collision", must_elaborate: false,
            src: "import Cambrian.Generated.Book\nopen Cambrian.Generated.Types\nexample : Book.address ⟨Side.buy, 0#64⟩ = Book.address ⟨Side.sell, 0#64⟩ := rfl\n" },
    ]);
}

#[test]
fn lean_identity_old_nat_collision_is_rejected() {
    run_lake_checks("cumul_lean_addr_nat.yaml", "IDENTITY-nat-collision", &[
        LeanCheck { name: "control", must_elaborate: true,
            src: "import Cambrian.Generated.Sequence\n#check @Sequence.address\n" },
        LeanCheck { name: "nat_collision", must_elaborate: false,
            src: "import Cambrian.Generated.Sequence\nexample : Sequence.address ⟨0⟩ = Sequence.address ⟨2^256⟩ := by unfold Sequence.address; congr 1\n" },
    ]);
}

#[test]
fn lean_identity_scalar_encodings_elaborate_in_both_profiles() {
    run_lake_checks("cumul_lean_identity_scalars.yaml", "IDENTITY-scalars", &[
        LeanCheck { name: "fields", must_elaborate: true, src: "import Cambrian.Generated.ScalarKey
example : ScalarKey.identityFields ⟨7#256, 9#64, true, .closed, 3#160, 2^256⟩ = [7, 9, 1, 1, 3, 2^256] := by decide
" },
    ]);
    run_lake_checks("cumul_lean_identity_scalars_nat.yaml", "IDENTITY-scalars-nat", &[
        LeanCheck { name: "fields", must_elaborate: true, src: "import Cambrian.Generated.ScalarKey
example : ScalarKey.identityFields ⟨2^256, -2, true, .closed, 3#160, 9⟩ = [2^256, 3, 1, 1, 3, 9] := by decide
example : ScalarKey.identityFields ⟨0, 2, false, .open, 0#160, 0⟩ = [0, 4, 0, 0, 0, 0] := by decide
" },
    ]);
}

#[test]
fn lean_identity_executable_digest_preserves_regression_inputs() {
    run_lake_checks("cumul_lean_identity_exec.yaml", "IDENTITY-exec", &[
        LeanCheck { name: "digest", must_elaborate: true, src: "import Cambrian.Generated.Pair
import Cambrian.Generated.Book
open Cambrian.Generated.Types
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
#eval show IO Unit from do
  unless Pair.salt ⟨(1#256) <<< 64, 0#256⟩ != Pair.salt ⟨0#256, 1#256⟩ do
    throw (IO.userError \"tuple bits lost\")
  unless Book.salt ⟨Side.buy, 0#64⟩ != Book.salt ⟨Side.sell, 0#64⟩ do
    throw (IO.userError \"enum tag lost\")
  unless Cambrian.identitySalt \"A\" [1, 23] != Cambrian.identitySalt \"A\" [12, 3] do
    throw (IO.userError \"field boundaries lost\")
  unless Cambrian.identitySalt \"A\" [1] != Cambrian.identitySalt \"A1\" [] do
    throw (IO.userError \"name boundary lost\")
" },
    ]);
}

#[test]
fn lean_identity_executable_nat_keeps_high_bits() {
    run_lake_checks("cumul_lean_identity_nat_exec.yaml", "IDENTITY-nat-exec", &[
        LeanCheck { name: "digest", must_elaborate: true, src: "import Cambrian.Generated.Sequence
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
#eval show IO Unit from do
  unless Sequence.salt ⟨0⟩ != Sequence.salt ⟨2^256⟩ do
    throw (IO.userError \"Nat high bits lost\")
" },
    ]);
}

/// Full ordered preimages differ; finite digest injectivity is not asserted.
#[test]
fn poc_lean2_02_salt_order_sensitive_lake() {
    run_lake_checks(
        "cumul_lean_addr_axiom.yaml",
        "LEAN2-02-lake",
        &[LeanCheck { name: "control", must_elaborate: true, src: LEAN_ADDR_CONTROL }],
    );
}

/// Axioms the generated Lean may declare; anything else is a soundness risk.
const ALLOWED_GENERATED_AXIOMS: &[(&str, &str)] = &[("Cambrian/Core.lean", "default")];

#[test]
fn desired_lean_addr_no_generated_axioms() {
    let out = unique_out("lean-addr-axioms");
    let lean = transpile_lean_yaml("cumul_lean_addr_axiom.yaml", &out);
    let _ = std::fs::remove_dir_all(&out);
    let mut found = Vec::new();
    for (path, contents) in &lean {
        for line in contents.lines() {
            let decl = line.trim_start();
            let decl = decl.strip_prefix("private ").unwrap_or(decl);
            let Some(rest) = decl.strip_prefix("axiom ") else { continue };
            let name = rest.split_whitespace().next().unwrap_or_default();
            if !ALLOWED_GENERATED_AXIOMS
                .iter()
                .any(|(file, allowed)| path.ends_with(file) && name == *allowed)
            {
                found.push(format!("{path}: {}", line.trim()));
            }
        }
    }
    assert!(found.is_empty(), "LEAN-ADDR: unexpected axioms\n{}", found.join("\n"));
}

#[test]
fn desired_lean_addr_axiom_exploits_lake() {
    run_lake_checks(
        "cumul_lean_addr_axiom.yaml",
        "LEAN-ADDR-exploits",
        &[
            LeanCheck { name: "control", must_elaborate: true, src: LEAN_ADDR_CONTROL },
            LeanCheck {
                name: "pair_false",
                must_elaborate: false,
                src: "import Cambrian.Generated.Pair
theorem salt_collide :
    Pair.salt ⟨(1#256) <<< 64, 0#256⟩ = Pair.salt ⟨0#256, 1#256⟩ := by
  unfold Pair.salt; decide
theorem pair_false : False := by
  have h := Pair.address_injective ⟨(1#256) <<< 64, 0#256⟩ ⟨0#256, 1#256⟩
    (by unfold Pair.address; rw [salt_collide])
  have := congrArg Pair.Identity.m_b h
  simp at this
",
            },
            LeanCheck {
                name: "book_false",
                must_elaborate: false,
                src: "import Cambrian.Generated.Book
open Cambrian.Generated.Types
theorem book_false : False := by
  have h := Book.address_injective ⟨Side.buy, 0#64⟩ ⟨Side.sell, 0#64⟩ (by rfl)
  have := congrArg Book.Identity.m_side h; cases this
",
            },
        ],
    );
}

#[test]
fn lean_addr_nat_truncation_does_not_prove_false() {
    run_lake_checks(
        "cumul_lean_addr_nat.yaml",
        "LEAN-ADDR-nat",
        &[
            LeanCheck {
                name: "nat_collision_control",
                must_elaborate: true,
                src: "import Cambrian.Generated.Sequence
example : Sequence.identityFields ⟨0⟩ ≠ Sequence.identityFields ⟨2^256⟩ := by decide
example : (⟨0⟩ : Sequence.Identity) ≠ ⟨2^256⟩ := by decide
",
            },
            LeanCheck {
                name: "nat_false",
                must_elaborate: false,
                src: "import Cambrian.Generated.Sequence
theorem nat_false : False := by
  have h := Sequence.address_injective ⟨0⟩ ⟨2^256⟩ (by
    unfold Sequence.address
    congr 1)
  have impossible := congrArg Sequence.Identity.serial h
  exact (by decide : (0 : Nat) ≠ 2^256) impossible
",
            },
        ],
    );
}

#[test]
fn desired_lean_nested_failure_lake() {
    run_lake_checks(
        "cumul_lean_nested_failure.yaml",
        "LEAN-nested-failure",
        &[
            LeanCheck {
                name: "control_hop_fails",
                must_elaborate: true,
                src: "import Cambrian.Generated.DeployerRoutes
open Cambrian.Generated
theorem hop_always_fails (w : World) (ctx : Cambrian.MsgCtx) :
    (Relay.Routes.hop w {} ctx 7).isOk = false := by
  simp [cambrian_route_simp, cambrian_pre_simp, Except.isOk, Except.toBool, bind, Except.bind,
    throw, throwThe, MonadExceptOf.throw]
",
            },
            LeanCheck {
                name: "nested_commits",
                must_elaborate: false,
                src: "import Cambrian.Generated.DeployerRoutes
open Cambrian.Generated
theorem nested_commits (w : World) (ctx : Cambrian.MsgCtx) :
    Deployer.Routes.nested w {} ctx =
      w.withDeployer {} { w.storage.deployer {} with
        m_n := Deployer.Members.M_m_n.nested (w.storage.deployer {}) ctx {} } := by
  simp [Deployer.Routes.nested, Cambrian.exceptGetD, World.withDeployer, cambrian_route_simp,
    cambrian_pre_simp, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
",
            },
        ],
    );
}

#[test]
fn desired_lean_sem03a_invariant_not_vacuous_lake() {
    run_lake_checks(
        "cumul_lean_sem03a_inv_vacuous.yaml",
        "LEAN-SEM-03a-vacuous",
        &[
            LeanCheck {
                name: "control_ctor_fails",
                must_elaborate: true,
                src: "import Cambrian.Generated.FailCtorSpec
open Cambrian.Generated
theorem ctor_always_fails (w : World) (inst : FailCtor.Identity) (ctx : Cambrian.MsgCtx) :
    (FailCtor.Routes.constructor w inst ctx).isOk = false := by
  simp [cambrian_route_simp, cambrian_pre_simp, Except.isOk, Except.toBool, bind, Except.bind]
",
            },
            LeanCheck {
                name: "false_check_proved",
                must_elaborate: false,
                src: "import Cambrian.Generated.FailCtorSpec
open FailCtor.Spec.Invariants.inv_fail_ctor in
example : type_of% @FailCtor.Spec.Invariants.inv_fail_ctor.inv_fail_ctor := by
  intro trace
  simp [cambrian_route_simp, cambrian_pre_simp, Cambrian.RouteResult.okImplies, bind, Except.bind]
",
            },
        ],
    );
}

#[test]
fn poc_lean2_01_value_send_propagates_transfer_failure() {
    let out = unique_out("lean2-01");
    let lean = transpile_lean_yaml("cumul_lean2_01_value_send_total.yaml", &out);
    let routes = lean
        .into_iter()
        .find(|(p, _)| p.ends_with("PayerRoutes.lean"))
        .map(|(_, c)| c)
        .expect("PayerRoutes.lean");
    assert!(
        routes.contains("← Cambrian.WorldState.call"),
        "LEAN2-01: value send must propagate via ←\n{routes}"
    );
    assert!(
        !routes.contains("exceptGetD"),
        "LEAN2-01: must not swallow transfer failure via exceptGetD\n{routes}"
    );
    if lean_gate_enabled() {
        run_lake_poc_must_pass("cumul_lean2_01_value_send_total.yaml", "LEAN2-01-lake");
    }
    let _ = std::fs::remove_dir_all(&out);
}

#[test]
fn poc_lean_sem03a_inv_ctor_error_propagation() {
    let out = unique_out("lean-sem03a");
    let lean = transpile_lean_yaml("cumul_lean_sem03a_inv_ctor.yaml", &out);
    let spec = lean
        .into_iter()
        .find(|(p, _)| p.ends_with("FailCtorSpec.lean"))
        .map(|(_, c)| c)
        .expect("FailCtorSpec.lean");
    assert!(
        spec.contains("Cambrian.RouteResult.okImplies")
            && spec.contains("FailCtor.Routes.constructor"),
        "LEAN-SEM-03a: fail-mode ctor must nest under okImplies\n{spec}"
    );
    assert!(
        !spec.contains("exceptGetD"),
        "LEAN-SEM-03a: must not mask ctor failure via exceptGetD\n{spec}"
    );
    if lean_gate_enabled() {
        run_lake_poc_must_pass("cumul_lean_sem03a_inv_ctor.yaml", "LEAN-SEM-03a-lake");
    }
    let _ = std::fs::remove_dir_all(&out);
}

#[test]
fn poc_lean_sem03c_cross_entity_propagates_callee_failure() {
    let out = unique_out("lean-sem03c");
    let lean = transpile_lean_yaml("cumul_lean_sem03c_cross_except.yaml", &out);
    let routes = lean
        .into_iter()
        .find(|(p, _)| p.ends_with("CallerRoutes.lean"))
        .map(|(_, c)| c)
        .expect("CallerRoutes.lean");
    assert!(
        routes.contains("← Callee.Routes.failAlways"),
        "LEAN-SEM-03c: cross-entity failing callee must bind via ←\n{routes}"
    );
    assert!(
        !routes.contains("exceptGetD"),
        "LEAN-SEM-03c: must not recover callee failure via exceptGetD\n{routes}"
    );
    if lean_gate_enabled() {
        run_lake_poc_must_pass("cumul_lean_sem03c_cross_except.yaml", "LEAN-SEM-03c-lake");
    }
    let _ = std::fs::remove_dir_all(&out);
}

#[test]
fn poc_lean_disp01_computable_dispatch() {
    let out = unique_out("lean-disp01");
    let lean = transpile_lean_yaml("cumul_lean_disp01_opaque.yaml", &out);
    // P9-3: an `Address<E>` of unknown identity is a call outside the program,
    // through the host (which may revert), not an opaque or computable wrapper.
    let host = lean
        .iter()
        .find(|(p, _)| p.ends_with("Host.lean"))
        .map(|(_, c)| c.clone())
        .expect("Host.lean");
    assert!(
        host.contains("_fail : ") && host.contains("Except Cambrian.ThrowCode"),
        "LEAN-DISP-01: void fail-mode dispatch goes through the host\n{host}"
    );
    assert!(!lean.iter().any(|(p, _)| p.ends_with("Dispatch.lean")), "no opaque Dispatch module");
    if lean_gate_enabled() {
        run_lake_poc_must_pass("cumul_lean_disp01_opaque.yaml", "LEAN-DISP-01-lake");
    }
    let _ = std::fs::remove_dir_all(&out);
}

#[test]
fn poc_lean_sem04_self_transfer_no_dead_variant() {
    let prelude = std::fs::read_to_string(
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("assets/lean-prelude/Cambrian/Evm.lean"),
    )
    .expect("Evm.lean");
    assert!(
        !prelude.contains("selfTransfer"),
        "LEAN-SEM-04: dead selfTransfer variant removed from prelude"
    );
    assert!(
        prelude.contains("if src = dst then"),
        "LEAN-SEM-04: self-transfer remains ledger no-op"
    );
}

#[test]
fn poc_lean_l7_skip_from_warning() {
    let project = load_yaml("cumul_lean_l7_skip_from.yaml");
    let diags = check_lean_target_compat(&project.merged);
    use cambrian_transpiler::validate::Severity;
    assert!(
        diags
            .iter()
            .any(|d| d.code == "L7" && matches!(d.severity, Severity::Error)),
        "LEAN-L7: skip from must be L7 error on Lean target"
    );
}

// ── Red-first desired semantics (ignored until slice lands) ───────────────

#[test]
fn poc_eva02_receive_from_legit_forge() {
    run_forge_poc(
        "cumul_eva02_receive_from.yaml",
        "CumulEva02ReceiveFrom.t.sol",
        "test_DESIRED_EVA02_legitSenderAccepted",
        "EVA-02-legit",
    );
}

#[test]
fn desired_p1c1_eva10_dual_init_validate_error() {
    let project = load_yaml("cumul_eva10_dual_init_route.yaml");
    let diags = validate(&project.merged);
    assert!(
        diags.iter().any(|d| d.code == "V71"),
        "desired EVA-10: V71 must reject dual init-route"
    );
}
