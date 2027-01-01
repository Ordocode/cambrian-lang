// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! SMAFD Run #13 — U9 regression matrix (Phase 8 closeout).
//!
//! SSOT: `docs/plans/smafd-run13-closeout-no-debt.md` § Phase 8 · handoff:
//! `docs/audit/HANDOFF_CAMBRIAN_RUN13_UPSTREAM_RESPONSE.md`.
//!
//! Each row re-invokes the canonical gate binary via nested `cargo test` so manage/CI can
//! run a single target: `cargo test --release -p cambrian-transpiler --test test_smafd_run13_regression_matrix`.

use std::path::PathBuf;
use std::process::Command;

fn workspace_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("workspace root")
        .to_path_buf()
}

fn run_nested_cargo_test(args: &[&str], label: &str) {
    let output = Command::new("cargo")
        .args(args)
        .current_dir(workspace_root())
        .output()
        .unwrap_or_else(|e| panic!("{label}: spawn cargo test: {e}"));
    let log = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(
        output.status.success(),
        "{label}: nested cargo test failed:\n{log}"
    );
}

/// **R1** — `smafd_canonical` EVM: `throw(90001)`, ctor hoist, full catalog `forge test`.
#[test]
fn run13_r1_smafd_canonical_fixture() {
    run_nested_cargo_test(
        &[
            "test",
            "--release",
            "-p",
            "cambrian-transpiler",
            "--test",
            "test_smafd_canonical_fixture",
        ],
        "R1 smafd_canonical EVM",
    );
}

/// **R2** — `smafd_lg013_lg014`: foreign const harness, cross-entity forge, lake smoke pins.
#[test]
fn run13_r2_smafd_lg013_lg014() {
    run_nested_cargo_test(
        &[
            "test",
            "--release",
            "-p",
            "cambrian-transpiler",
            "--test",
            "test_smafd_lg013_lg014",
        ],
        "R2 smafd_lg013_lg014",
    );
}

/// **R3** — cumulative audit EVA-04 nested deploy init (`cumul_eva04_init_nested_deploy`).
#[test]
fn run13_r3_cumulative_eva04_nested_deploy() {
    run_nested_cargo_test(
        &[
            "test",
            "--release",
            "-p",
            "cambrian-transpiler",
            "--test",
            "test_audit_cumulative_poc",
            "poc_eva04_nested_deploy_forge",
            "--",
            "--exact",
            "--nocapture",
        ],
        "R3 cumul EVA-04",
    );
}

/// **R4** — validate pins: V72 / V74 platform throws + V73 deploy+constructor hygiene.
#[test]
fn run13_r4_validate_v67_v70_v73() {
    run_nested_cargo_test(
        &[
            "test",
            "--release",
            "-p",
            "cambrian-transpiler",
            "--test",
            "test_validate",
            "expect_throw_platform",
            "--",
            "--nocapture",
        ],
        "R4 validate V72/V74 platform",
    );
    run_nested_cargo_test(
        &[
            "test",
            "--release",
            "-p",
            "cambrian-transpiler",
            "--test",
            "test_validate",
            "deploy_peer_then_call_constructor",
            "--",
            "--nocapture",
        ],
        "R4 validate V73",
    );
}

/// **R5** — byte-identical / standing corpora guards outside Q16-C regen manifest.
#[test]
#[ignore = "frozen: predictor (R1, C46)"]
fn run13_r5_standing_corpora_guards() {
    if !workspace_root().join("cambrian-predict/Cargo.toml").exists() {
        eprintln!("skip R5: cambrian-predict is not in this tree (public snapshot)");
        return;
    }
    run_nested_cargo_test(
        &[
            "test",
            "--release",
            "-p",
            "cambrian-predict",
            "--test",
            "standing_corpora_guards",
        ],
        "R5 standing_corpora_guards",
    );
}
