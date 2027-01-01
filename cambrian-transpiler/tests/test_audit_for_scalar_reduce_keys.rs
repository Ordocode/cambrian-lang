// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! TI-02 — a pure fn iterating a map parameter's keys passes the key array and
//! leaves the otherwise unread mapping parameter unnamed (solc 5667 under
//! `deny = "warnings"`). The original fixture, `for k in m.keys() { k + 1 }` as a
//! `u64`, is ill-typed (an `address` has no `+`, a `for` value is a `Vec`).

#[path = "harness/tools.rs"]
mod tools;
use tools::has_forge;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

const FIXTURE: &str = r#"
library TokenSpec {
    pure fn count_key_slots(m: HashMap<address, u128>) -> u64 {
        m.keys().fold(0, |acc, _k| acc + 1)
    }
}

entity KeyCountHost {
    routes {
        #[factory_only]
        constructor() => []
        view count() -> u64 => [ return(TokenSpec::count_key_slots(m_map)) ]
    }
    m_map: HashMap<address, u128> {
        in constructor() => HashMap::new()
    }
}
"#;

static OUT_COUNTER: AtomicU64 = AtomicU64::new(0);

fn unique_out_dir() -> PathBuf {
    let n = OUT_COUNTER.fetch_add(1, Ordering::Relaxed);
    std::env::temp_dir().join(format!(
        "cambrian-scalar-reduce-{}-{}",
        std::process::id(),
        n
    ))
}

fn transpiler_bin() -> PathBuf {
    // The test executable's own path is no guide: cargo 1.100 moved it.
    PathBuf::from(env!("CARGO_BIN_EXE_cambrian-transpiler"))
}

fn write_fixture_cam(dir: &Path) {
    fs::write(dir.join("key_count.cam"), FIXTURE).expect("write cam");
    fs::write(
        dir.join("project.yaml"),
        "name: scalar-reduce-keys\n\
         target: evm\n\
         output_dir: build/\n\
         sources:\n\
           - key_count.cam\n",
    )
    .expect("write yaml");
}

fn ensure_forge_std(out_dir: &Path) {
    if out_dir.join("lib/forge-std").is_dir() {
        return;
    }
    cambrian_transpiler::codegen::evm_test_codegen::install_forge_std(out_dir)
        .unwrap_or_else(|e| panic!("{e}"));
}

#[test]
fn scalar_reduce_keys_uses_return_type_for_acc_forge_build() {
    if !has_forge() {
        panic!("forge required for scalar_reduce_keys_uses_return_type_for_acc_forge_build");
    }

    let work = unique_out_dir();
    let _ = fs::remove_dir_all(&work);
    fs::create_dir_all(&work).expect("mkdir work");
    write_fixture_cam(&work);

    let out_dir = work.join("build");
    let output = Command::new(transpiler_bin())
        .args([
            "--project",
            work.join("project.yaml").to_str().unwrap(),
        ])
        .arg("-o")
        .arg(&out_dir)
        .arg("--target")
        .arg("evm")
        .output()
        .expect("transpile");
    assert!(
        output.status.success(),
        "transpile failed:\n{}",
        String::from_utf8_lossy(&output.stderr)
    );

    let combined = fs::read_dir(out_dir.join("src"))
        .expect("read src")
        .filter_map(|e| e.ok())
        .find(|e| {
            e.path()
                .file_name()
                .and_then(|n| n.to_str())
                .map(|n| n.ends_with("_project.sol"))
                .unwrap_or(false)
        })
        .map(|e| fs::read_to_string(e.path()).expect("read combined sol"))
        .expect("combined project .sol");
    assert!(
        combined.contains("mapping(address => uint128) storage, address[] storage m_keys"),
        "unused mapping param must be unnamed so solc 5667 cannot fail the build:\n{combined}"
    );
    assert!(
        combined.contains("uint64 acc = 0;"),
        "the accumulator takes the return type:\n{combined}"
    );
    assert!(
        combined.contains("count_key_slots(m_map, m_map_keys)"),
        "the caller passes the key array:\n{combined}"
    );

    fs::write(
        out_dir.join("foundry.toml"),
        r#"[profile.default]
src = "src"
out = "out"
libs = ["lib"]
solc_version = "0.8.24"
optimizer = false
deny = "warnings"

[lint]
lint_on_build = false
"#,
    )
    .expect("foundry.toml");
    ensure_forge_std(&out_dir);

    let forge = Command::new("forge")
        .args(["build", "--root"])
        .arg(&out_dir)
        .output()
        .expect("forge build");

    let log = format!(
        "stdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&forge.stdout),
        String::from_utf8_lossy(&forge.stderr)
    );
    let _ = fs::remove_dir_all(&work);

    assert!(forge.status.success(), "forge build failed:\n{log}");
}

#[test]
fn scalar_reduce_over_address_keys_is_a_type_error() {
    let work = unique_out_dir();
    let _ = fs::remove_dir_all(&work);
    fs::create_dir_all(&work).expect("mkdir work");
    write_fixture_cam(&work);
    fs::write(
        work.join("key_count.cam"),
        FIXTURE.replace("m.keys().fold(0, |acc, _k| acc + 1)", "for k in m.keys() { k + 1 }"),
    )
    .expect("write cam");
    let output = Command::new(transpiler_bin())
        .args(["--project", work.join("project.yaml").to_str().unwrap()])
        .output()
        .expect("transpile");
    let stderr = String::from_utf8_lossy(&output.stderr);
    let _ = fs::remove_dir_all(&work);
    assert!(!output.status.success(), "{stderr}");
    assert!(stderr.contains("[Y03]") && stderr.contains("`+` is not defined on `address`"), "{stderr}");
}
