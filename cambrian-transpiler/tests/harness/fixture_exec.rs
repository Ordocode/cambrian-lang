// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! Execute a `tests/fixtures/<name>/` project end to end: CLI transpile into a
//! scratch copy, then `forge test` (with an optional hand-written probe) or
//! `lake build` + `lake env lean <proofs>.lean`.
//!
//! Include from integration-test binaries:
//! ```ignore
//! #[path = "harness/fixture_exec.rs"]
//! mod fixture_exec;
//! ```
//!
//! Forge legs skip without `forge` unless `CAMBRIAN_REQUIRE_FORGE=1` (see
//! `tools.rs`); lake legs run only under `CAMBRIAN_TEST_LEAN_BUILD=1`. `test_ci_forge_coverage`
//! treats every binary that includes this file as forge-using.

#![allow(dead_code)]

use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::OnceLock;

static WORK_COUNTER: AtomicU64 = AtomicU64::new(0);

#[path = "tools.rs"]
mod tools;

pub fn require_forge(tag: &str) -> bool {
    if tools::has_forge() {
        return true;
    }
    eprintln!("skipping {tag}: forge not on PATH");
    false
}

pub fn require_lake(tag: &str) -> bool {
    if !tools::env_flag("CAMBRIAN_TEST_LEAN_BUILD") {
        eprintln!("skipping {tag}: set CAMBRIAN_TEST_LEAN_BUILD=1");
        return false;
    }
    tools::has_lake()
}

pub fn fixture_dir(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures").join(name)
}

pub fn fixture_text(name: &str, file: &str) -> String {
    let path = fixture_dir(name).join(file);
    std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("read {}: {e}", path.display()))
}

/// Fresh scratch directory holding a copy of every regular file of the fixture.
/// The copy keeps the fixture's directory name: projects without `name:` derive
/// emitted file names (`src/_<dir>_project.sol`) from it, and probes import those.
pub fn scratch_copy(fixture: &str, tag: &str) -> PathBuf {
    let n = WORK_COUNTER.fetch_add(1, Ordering::Relaxed);
    let parent = std::env::temp_dir().join(format!(
        "cambrian-fixture-{fixture}-{tag}-{}-{n}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&parent);
    let dir = parent.join(fixture);
    std::fs::create_dir_all(&dir).expect("mkdir scratch");
    for entry in std::fs::read_dir(fixture_dir(fixture)).expect("read fixture dir") {
        let path = entry.expect("fixture entry").path();
        if path.is_file() {
            std::fs::copy(&path, dir.join(path.file_name().unwrap())).expect("copy fixture file");
        }
    }
    dir
}

/// `cambrian-transpiler --project <dir>/<yaml>`; output lands in the yaml's `output_dir`.
pub fn transpile(dir: &Path, yaml: &str) {
    let out = Command::new(env!("CARGO_BIN_EXE_cambrian-transpiler"))
        .arg("--project")
        .arg(dir.join(yaml))
        .output()
        .expect("run cambrian-transpiler");
    assert!(
        out.status.success(),
        "transpile {}/{yaml} failed:\n{}{}",
        dir.display(),
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
}

fn forge_std() -> &'static Path {
    static DIR: OnceLock<PathBuf> = OnceLock::new();
    DIR.get_or_init(|| {
        let root = std::env::temp_dir().join(format!("cambrian-fixture-forge-std-{}", std::process::id()));
        let lib = root.join("lib/forge-std");
        if !lib.join("src/Test.sol").is_file() {
            let _ = std::fs::remove_dir_all(&root);
            std::fs::create_dir_all(&root).expect("mkdir forge-std root");
            cambrian_transpiler::codegen::evm_test_codegen::install_forge_std(&root)
                .unwrap_or_else(|e| panic!("{e}"));
            assert!(lib.join("src/Test.sol").is_file(), "forge-std install left no src/Test.sol");
        }
        lib
    })
}

/// Link forge-std into `<build>/lib` and copy `probes` (fixture-relative) into `<build>/test`.
pub fn prepare_forge(build: &Path, fixture: &str, probes: &[&str]) {
    let lib = build.join("lib");
    std::fs::create_dir_all(&lib).expect("mkdir lib");
    let link = lib.join("forge-std");
    if !link.exists() {
        #[cfg(unix)]
        std::os::unix::fs::symlink(forge_std(), &link).expect("symlink forge-std");
        #[cfg(not(unix))]
        panic!("fixture_exec needs a unix symlink for forge-std");
    }
    std::fs::create_dir_all(build.join("test")).expect("mkdir test");
    for probe in probes {
        std::fs::copy(fixture_dir(fixture).join(probe), build.join("test").join(probe))
            .unwrap_or_else(|e| panic!("copy probe {probe}: {e}"));
    }
}

/// `forge test <args>` in `build`; returns (success, stdout+stderr).
pub fn forge_test(build: &Path, args: &[&str]) -> (bool, String) {
    let out = Command::new("forge")
        .arg("test")
        .args(args)
        .current_dir(build)
        .output()
        .expect("run forge test");
    let log = format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    (out.status.success(), log)
}

pub fn assert_forge_passes(build: &Path, args: &[&str]) -> String {
    let (ok, log) = forge_test(build, args);
    assert!(ok, "forge test {args:?} in {} failed:\n{log}", build.display());
    log
}

/// Expected red: forge must fail and the log must name `needle`.
pub fn assert_forge_fails_with(build: &Path, args: &[&str], needle: &str) {
    let (ok, log) = forge_test(build, args);
    assert!(!ok, "forge test {args:?} in {} unexpectedly passed:\n{log}", build.display());
    assert!(log.contains(needle), "forge failure lacks `{needle}`:\n{log}");
}

fn lake(lean_dir: &Path, args: &[&str]) -> (bool, String) {
    let out = Command::new("lake")
        .args(args)
        .current_dir(lean_dir)
        .output()
        .expect("run lake");
    let log = format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    (out.status.success(), log)
}

pub fn assert_lake_builds(lean_dir: &Path) {
    let (ok, log) = lake(lean_dir, &["build"]);
    assert!(ok, "lake build in {} failed:\n{log}", lean_dir.display());
}

/// `lake env lean <proofs>` must elaborate without errors or `sorryAx`.
pub fn assert_proofs_check(lean_dir: &Path, proofs: &Path) {
    let (ok, log) = lake(lean_dir, &["env", "lean", proofs.to_str().expect("utf8 path")]);
    assert!(ok, "{} does not check:\n{log}", proofs.display());
    assert!(!log.contains("sorryAx"), "{} depends on sorry:\n{log}", proofs.display());
}

/// Every theorem of the generated spec `spec_rel` (a `test` block's statement)
/// is proved by `decide`, replacing its `sorry` or `first | … | sorry` proof.
pub fn assert_spec_decides(lean_dir: &Path, spec_rel: &str) {
    let spec = std::fs::read_to_string(lean_dir.join(spec_rel)).expect("read spec");
    let mut out = String::new();
    let mut lines = spec.lines().peekable();
    while let Some(line) = lines.next() {
        if line == ":= by sorry" || line == ":= by" {
            while lines.peek().is_some_and(|l| l.starts_with("  first") || l.starts_with("    |")) {
                lines.next();
            }
            out.push_str(":= by decide\n");
        } else if let Some(rest) = line.strip_prefix("theorem ") {
            out.push_str(&format!("theorem decided_{rest}\n"));
        } else {
            out.push_str(line);
            out.push('\n');
        }
    }
    assert!(out.contains(":= by decide"), "{spec_rel} has no theorem");
    let path = lean_dir.join("Decided.lean");
    std::fs::write(&path, out).expect("write Decided.lean");
    assert_proofs_check(lean_dir, &path);
}

/// `lake env lean <proofs>` must be rejected with an elaboration error.
pub fn assert_proofs_rejected(lean_dir: &Path, proofs: &Path) {
    let (ok, log) = lake(lean_dir, &["env", "lean", proofs.to_str().expect("utf8 path")]);
    assert!(!ok && log.contains("error:"), "{} unexpectedly checks:\n{log}", proofs.display());
}
