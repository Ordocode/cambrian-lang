// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! EVM compile regression via **Forge** (`forge build`), not direct `solc`.
//!
//! Transpiles `.cam` fixtures and asserts the generated Foundry project
//! compiles. See [docs/AUDIT_EVM_LEAN.md](../../docs/AUDIT_EVM_LEAN.md).

#[path = "harness/tools.rs"]
mod tools;
#[path = "harness/fixture_exec.rs"]
mod fixture_exec;
use tools::has_forge;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use cambrian_transpiler::target::Domain;

#[path = "corpus/mod.rs"]
mod corpus;

// Each helper invocation gets a unique suffix so concurrent tests that
// happen to operate on the same fixture (e.g. the dedicated
// `evm_target_counter_compiles_with_solc` and the bulk
// `evm10_all_fixtures_compile_with_solc` both touching `counter.cam`)
// don't race on `remove_dir_all` / `create_dir_all` of the same path.
static OUT_DIR_COUNTER: AtomicU64 = AtomicU64::new(0);

fn unique_out_dir(prefix: &str, stem: &str) -> PathBuf {
    let n = OUT_DIR_COUNTER.fetch_add(1, Ordering::Relaxed);
    std::env::temp_dir().join(format!(
        "cambrian-evm-{}-{}-{}-{}",
        prefix,
        stem,
        std::process::id(),
        n
    ))
}

fn transpiler_bin() -> PathBuf {
    // `CARGO_BIN_EXE_*` rather than a walk up from `current_exe()`: the two
    // are the same path under the classic `target/debug/deps` layout, but a
    // cargo configured with a split build directory puts the test executable
    // somewhere else entirely, and the walk then points at a file that does
    // not exist. The failure reads as "No such file or directory" from the
    // spawn, which names neither the binary nor the layout.
    PathBuf::from(env!("CARGO_BIN_EXE_cambrian-transpiler"))
}

const FOUNDRY_TOML: &str = r#"[profile.default]
src = "src"
out = "out"
libs = ["lib"]
solc_version = "0.8.24"
auto_detect_solc = false
evm_version = "cancun"
optimizer = false
optimizer_runs = 200
via_ir = false

[lint]
lint_on_build = false
"#;

fn run_transpiler(input: &Path, out_dir: &Path) -> std::process::Output {
    Command::new(transpiler_bin())
        .arg(input)
        .arg("-o")
        .arg(out_dir)
        .arg("--target")
        .arg("evm")
        .output()
        .expect("failed to run transpiler")
}

/// Prefer a compact, actionable forge failure line (stderr first). The old
/// reporter took `err.lines().next()`, which was always the literal
/// `"stdout:"` prefix and hid the real diagnostic.
fn format_forge_failure(stdout: &str, stderr: &str) -> String {
    let pick = |s: &str| {
        s.lines()
            .map(str::trim)
            .find(|l| {
                !l.is_empty()
                    && *l != "stdout:"
                    && *l != "stderr:"
                    && !l.starts_with("Compiling ")
                    && !l.starts_with("Solc ")
            })
            .unwrap_or("")
            .to_string()
    };
    let summary = {
        let from_err = pick(stderr);
        if !from_err.is_empty() {
            from_err
        } else {
            pick(stdout)
        }
    };
    format!(
        "summary: {}\nstdout:\n{}\nstderr:\n{}",
        if summary.is_empty() {
            "(empty forge output)".to_string()
        } else {
            summary
        },
        stdout,
        stderr
    )
}

// ---------------------------------------------------------------------------
// Helpers
// ---------------------------------------------------------------------------

fn check_fixture_transpile_only(fixture: &Path) -> (bool, String) {
    let stem = fixture.file_stem().unwrap_or_default().to_string_lossy();
    let out_dir = unique_out_dir("tp", &stem);
    let _ = std::fs::remove_dir_all(&out_dir);
    std::fs::create_dir_all(&out_dir).expect("create temp dir");
    let tp_out = run_transpiler(fixture, &out_dir);
    let ok = tp_out.status.success();
    let err = String::from_utf8_lossy(&tp_out.stderr).to_string();
    let _ = std::fs::remove_dir_all(&out_dir);
    (ok, err)
}

fn check_fixture_with_forge(fixture: &Path) -> (bool, bool, String) {
    let stem = fixture.file_stem().unwrap_or_default().to_string_lossy();
    let out_dir = unique_out_dir("forge", &stem);
    let _ = std::fs::remove_dir_all(&out_dir);
    std::fs::create_dir_all(&out_dir).expect("create temp dir");

    let tp_out = run_transpiler(fixture, &out_dir);
    if !tp_out.status.success() {
        let err = String::from_utf8_lossy(&tp_out.stderr).to_string();
        let _ = std::fs::remove_dir_all(&out_dir);
        return (false, false, err);
    }

    // Transpiler writes `src/<Entity>.sol`; Forge needs a project root.
    let src_dir = out_dir.join("src");
    if !src_dir.is_dir() {
        let _ = std::fs::remove_dir_all(&out_dir);
        return (false, false, "no src/ directory in transpiler output".to_string());
    }

    let sol_count = std::fs::read_dir(&src_dir)
        .ok()
        .map(|rd| {
            rd.filter_map(|e| e.ok())
                .filter(|e| e.path().extension().map_or(false, |ext| ext == "sol"))
                .count()
        })
        .unwrap_or(0);
    if sol_count == 0 {
        let _ = std::fs::remove_dir_all(&out_dir);
        return (false, false, "no .sol file generated under src/".to_string());
    }

    std::fs::write(out_dir.join("foundry.toml"), FOUNDRY_TOML).expect("write foundry.toml");

    let forge = Command::new("forge")
        .args(["build", "--root"])
        .arg(&out_dir)
        .args(["--skip", ".t.sol", "--use", "0.8.24"])
        .output()
        .expect("run forge build");

    let ok = forge.status.success();
    let err = if ok {
        String::new()
    } else {
        format_forge_failure(
            &String::from_utf8_lossy(&forge.stdout),
            &String::from_utf8_lossy(&forge.stderr),
        )
    };
    let _ = std::fs::remove_dir_all(&out_dir);
    (true, ok, err)
}

// ---------------------------------------------------------------------------
// Existing integration tests
// ---------------------------------------------------------------------------

#[test]
fn evm_target_counter_compiles_with_solc() {
    if !has_forge() {
        eprintln!("skipping: forge not found in PATH");
        return;
    }

    let (tp_ok, solc_ok, err) = check_fixture_with_forge(Path::new("../contracts/counter.cam"));
    assert!(tp_ok, "transpiler failed for counter");
    assert!(solc_ok, "forge failed for counter:\n{}", err);
}

#[test]
fn evm6_m1_extern_entity_compiles_with_solc() {
    if !has_forge() {
        eprintln!("skipping: forge not found in PATH");
        return;
    }

    let (tp_ok, solc_ok, err) = check_fixture_with_forge(
        Path::new("../contracts/extern_token_caller.cam"),
    );
    assert!(tp_ok, "transpiler failed for extern_token_caller");
    assert!(solc_ok, "forge failed for extern_token_caller:\n{}", err);
}

#[test]
fn evm_target_complex_route_compiles_with_solc() {
    if !has_forge() {
        eprintln!("skipping: forge not found in PATH");
        return;
    }

    let out_dir = std::env::temp_dir().join("cambrian-evm-complex");
    let _ = std::fs::remove_dir_all(&out_dir);
    std::fs::create_dir_all(&out_dir).expect("create temp out dir");

    let cam_source = r#"
extern entity Receiver {
    accept route notify(amount: u64);
}

entity Messenger {
    routes {
        authorize(owner: address, admin: address, to: Address<Receiver>, amount: u64)
            where (msg::sender == owner || msg::sender == admin) : throw 41 &&
                  amount > 0 : throw 42
            => [
                notify(amount) ~> to with { value: amount }
                ~> to with { value: amount }
            ]
    }
    m_count: u64 {
        in authorize(owner, admin, to, amount) => m_count + amount
    }
}
"#;
    let cam_file = out_dir.join("messenger.cam");
    std::fs::write(&cam_file, cam_source).expect("write .cam fixture");

    let output = run_transpiler(&cam_file, &out_dir);
    assert!(
        output.status.success(),
        "transpiler failed:\n{}",
        String::from_utf8_lossy(&output.stderr)
    );

    std::fs::write(out_dir.join("foundry.toml"), FOUNDRY_TOML).expect("write foundry.toml");

    let forge = Command::new("forge")
        .args(["build", "--root"])
        .arg(&out_dir)
        .args(["--use", "0.8.24"])
        .output()
        .expect("failed to run forge build");
    assert!(
        forge.status.success(),
        "forge build failed:\n{}",
        format_forge_failure(
            &String::from_utf8_lossy(&forge.stdout),
            &String::from_utf8_lossy(&forge.stderr),
        )
    );

    let _ = std::fs::remove_dir_all(&out_dir);
}

// ---------------------------------------------------------------------------
// P8: regression suite over the shared EVM-domain corpus
// ---------------------------------------------------------------------------

/// Fixtures that transpile to EVM Solidity but produce code that
/// `solc` rejects today. Keys are corpus keys (`counter`,
/// `marketplace/ledger`). Graduation panic when an entry starts compiling.
const ALL_FIXTURES_SOLC_KNOWN_BROKEN: &[(&str, &str)] = &[];

#[test]
fn evm10_all_fixtures_transpile_successfully() {
    let fixtures = corpus::domain_fixtures(Domain::Evm);
    assert!(
        !fixtures.is_empty(),
        "EVM-domain corpus is empty — check corpus::domain_fixtures"
    );
    let mut failures: Vec<(String, String)> = vec![];

    for fx in &fixtures {
        assert!(
            fx.path.exists(),
            "corpus fixture missing on disk: {} ({})",
            fx.key,
            fx.path.display()
        );
        let (ok, err) = check_fixture_transpile_only(&fx.path);
        if !ok {
            failures.push((fx.key.clone(), err));
        }
    }

    if !failures.is_empty() {
        let msgs: Vec<String> = failures
            .iter()
            .map(|(n, e)| format!("  [{}]: {}", n, e.lines().next().unwrap_or("error")))
            .collect();
        panic!(
            "{} fixture(s) failed to transpile:\n{}",
            failures.len(),
            msgs.join("\n")
        );
    }
}

#[test]
fn evm10_all_fixtures_compile_with_solc() {
    if !has_forge() {
        eprintln!("skipping: forge not found in PATH");
        return;
    }

    let fixtures = corpus::domain_fixtures(Domain::Evm);
    let mut failures: Vec<(String, String)> = vec![];

    let known_broken: std::collections::HashSet<&str> = ALL_FIXTURES_SOLC_KNOWN_BROKEN
        .iter()
        .map(|(n, _)| *n)
        .collect();
    let mut graduated: Vec<String> = vec![];
    for fx in &fixtures {
        assert!(
            fx.path.exists(),
            "corpus fixture missing on disk: {} ({})",
            fx.key,
            fx.path.display()
        );
        let is_known_broken = known_broken.contains(fx.key.as_str());
        let (tp_ok, solc_ok, err) = check_fixture_with_forge(&fx.path);
        if is_known_broken {
            if tp_ok && solc_ok {
                graduated.push(fx.key.clone());
            }
            continue;
        }
        if !tp_ok {
            failures.push((format!("{} [transpiler]", fx.key), err));
        } else if !solc_ok {
            failures.push((format!("{} [solc]", fx.key), err));
        }
    }

    if !graduated.is_empty() {
        panic!(
            "{} fixture(s) now compile cleanly with solc — remove them from `ALL_FIXTURES_SOLC_KNOWN_BROKEN`:\n  {}",
            graduated.len(),
            graduated.join("\n  ")
        );
    }

    if !failures.is_empty() {
        let msgs: Vec<String> = failures
            .iter()
            .map(|(n, e)| {
                // Prefer the `summary:` line produced by `format_forge_failure`;
                // fall back to the first non-empty diagnostic line.
                let summary = e
                    .lines()
                    .find_map(|l| l.strip_prefix("summary: "))
                    .map(str::trim)
                    .filter(|l| !l.is_empty())
                    .or_else(|| {
                        e.lines()
                            .map(str::trim)
                            .find(|l| {
                                !l.is_empty()
                                    && *l != "stdout:"
                                    && *l != "stderr:"
                                    && !l.starts_with("Compiling ")
                            })
                    })
                    .unwrap_or("error");
                format!("  [{n}]: {summary}")
            })
            .collect();
        panic!(
            "{} fixture(s) failed:\n{}\n\n(full forge logs above per failure `summary`)",
            failures.len(),
            msgs.join("\n")
        );
    }
}

/// Sanity check: every EVM-domain [`corpus::REJECTED_ON`] entry must hit
/// the documented validator code when transpiled for `--target evm`.
/// Graduation panic when an entry starts accepting.
#[test]
fn evm10_incompatible_fixtures_fail_validation() {
    let by_key: std::collections::BTreeMap<_, _> = corpus::contracts_primaries()
        .into_iter()
        .map(|f| (f.key.clone(), f))
        .collect();
    let mut bad: Vec<String> = vec![];
    for (key, domain, expected_code, _reason) in corpus::REJECTED_ON {
        if *domain != Domain::Evm {
            continue;
        }
        let Some(fx) = by_key.get(*key) else {
            bad.push(format!(
                "{key}: fixture file missing (drop the entry from REJECTED_ON)"
            ));
            continue;
        };
        let (ok, err) = check_fixture_transpile_only(&fx.path);
        if ok {
            bad.push(format!(
                "{key}: now transpiles cleanly to EVM — remove from REJECTED_ON (expected error code {expected_code})"
            ));
            continue;
        }
        if !err.contains(&format!("[{}]", expected_code)) {
            bad.push(format!(
                "{key}: failed for a different reason than {expected_code} — update the expected code or fix the fixture\n--- transpiler output ---\n{err}"
            ));
        }
    }
    if !bad.is_empty() {
        panic!(
            "{} EVM-incompatible fixture issue(s):\n  {}",
            bad.len(),
            bad.join("\n  ")
        );
    }
}

// ---------------------------------------------------------------------------
// EVM-11: cross-contract view call — dedicated solc test
// ---------------------------------------------------------------------------

#[test]
fn evm11_token_query_fixture_transpiles() {
    let (ok, err) = check_fixture_transpile_only(Path::new("../contracts/token_query.cam"));
    assert!(ok, "token_query transpiler failed:\n{}", err);
}

#[test]
fn evm11_token_query_fixture_compiles_with_solc() {
    if !has_forge() {
        eprintln!("skipping: forge not found in PATH");
        return;
    }
    let (tp_ok, solc_ok, err) = check_fixture_with_forge(Path::new("../contracts/token_query.cam"));
    assert!(tp_ok, "token_query transpiler failed:\n{}", err);
    assert!(solc_ok, "token_query forge failed:\n{}", err);
}

// ---------------------------------------------------------------------------
// EVM `for` loop lowering — dedicated transpile + solc + shape test.
//
// Verifies that:
//   1. `loop_evm.cam` transpiles cleanly with no `E07` warnings.
//   2. The generated Solidity contains both lowered loop shapes
//      (Range and Vec<T>) — i.e. real `for (uint256 _i = 0; _i < ...; ++_i) { ... }`
//      blocks, not `revert("EVM: functional iterator not supported")`.
//   3. The generated Solidity actually compiles with solc.
// ---------------------------------------------------------------------------

#[test]
fn evm_for_loop_fixture_transpiles_without_e07() {
    let (ok, err) = check_fixture_transpile_only(Path::new("../contracts/loop_evm.cam"));
    assert!(ok, "loop_evm transpiler failed:\n{}", err);
    assert!(
        !err.contains("[E07]"),
        "loop_evm should not emit any E07 warnings (got:\n{})",
        err
    );
}

#[test]
fn evm_for_loop_fixture_emits_solidity_for_loops() {
    let out_dir = std::env::temp_dir().join("cambrian-evm-for-loop-shape");
    let _ = std::fs::remove_dir_all(&out_dir);
    std::fs::create_dir_all(&out_dir).expect("create temp dir");

    let tp_out = run_transpiler(Path::new("../contracts/loop_evm.cam"), &out_dir);
    assert!(
        tp_out.status.success(),
        "transpiler failed:\n{}",
        String::from_utf8_lossy(&tp_out.stderr)
    );

    let sol_path = [out_dir.join("src"), out_dir.clone()]
        .iter()
        .filter_map(|d| std::fs::read_dir(d).ok())
        .flat_map(|rd| rd.filter_map(|e| e.ok()).map(|e| e.path()))
        .find(|p| p.extension().map_or(false, |ext| ext == "sol"))
        .expect("at least one .sol file");
    let body = std::fs::read_to_string(&sol_path).expect("read sol");

    assert!(
        body.contains("for (uint256 "),
        "expected at least one Solidity `for (uint256 ` loop in:\n{}",
        body
    );
    assert!(
        !body.contains("EVM: functional iterator not supported"),
        "expected no fallback revert stub, got:\n{}",
        body
    );
    // Range form: the loop variable runs over the range in its element type.
    assert!(
        body.contains("for (uint32 i = 0; i < n; ++i) {"),
        "expected range-form loop `for (uint32 i = 0; i < n; ++i)` in:\n{}",
        body
    );
    // Vec<T> form: indexed access into a Vec parameter.
    assert!(
        body.contains("xs[_cam_tmp"),
        "expected Vec<T>-form loop binding `xs[_cam_tmpN]` in:\n{}",
        body
    );

    let _ = std::fs::remove_dir_all(&out_dir);
}

#[test]
fn evm_for_loop_fixture_compiles_with_solc() {
    if !has_forge() {
        eprintln!("skipping: forge not found in PATH");
        return;
    }
    let (tp_ok, solc_ok, err) =
        check_fixture_with_forge(Path::new("../contracts/loop_evm.cam"));
    assert!(tp_ok, "loop_evm transpiler failed:\n{}", err);
    assert!(solc_ok, "loop_evm forge failed:\n{}", err);
}

// ---------------------------------------------------------------------------
// EVM `.fold(init, |acc, x| body)` lowering — dedicated transpile +
// solc + shape test (sibling to the `for`-loop variant above).
// ---------------------------------------------------------------------------

#[test]
fn evm_fold_fixture_transpiles_without_e07() {
    let (ok, err) = check_fixture_transpile_only(Path::new("../contracts/fold_evm.cam"));
    assert!(ok, "fold_evm transpiler failed:\n{}", err);
    assert!(
        !err.contains("[E07]"),
        "fold_evm should not emit any E07 warnings (got:\n{})",
        err
    );
}

#[test]
fn evm_fold_fixture_emits_imperative_loops() {
    let out_dir = std::env::temp_dir().join("cambrian-evm-fold-shape");
    let _ = std::fs::remove_dir_all(&out_dir);
    std::fs::create_dir_all(&out_dir).expect("create temp dir");

    let tp_out = run_transpiler(Path::new("../contracts/fold_evm.cam"), &out_dir);
    assert!(
        tp_out.status.success(),
        "transpiler failed:\n{}",
        String::from_utf8_lossy(&tp_out.stderr)
    );

    let sol_path = [out_dir.join("src"), out_dir.clone()]
        .iter()
        .filter_map(|d| std::fs::read_dir(d).ok())
        .flat_map(|rd| rd.filter_map(|e| e.ok()).map(|e| e.path()))
        .find(|p| p.extension().map_or(false, |ext| ext == "sol"))
        .expect("at least one .sol file");
    let body = std::fs::read_to_string(&sol_path).expect("read sol");

    assert!(
        body.contains("for (uint256 "),
        "expected at least one lowered fold for-loop in:\n{}",
        body
    );
    assert!(
        body.contains("uint256 r = x;"),
        "expected sqrt accumulator init `uint256 r = x;` in:\n{}",
        body
    );
    assert!(
        body.contains("uint256 acc = 0;"),
        "expected scalar fold accumulator init `uint256 acc = 0;` in:\n{}",
        body
    );
    assert!(
        !body.contains("EVM: closure-as-value"),
        "supported `.fold` shape must not fall back to the closure-as-value revert:\n{}",
        body
    );

    let _ = std::fs::remove_dir_all(&out_dir);
}

#[test]
fn evm_fold_fixture_compiles_with_solc() {
    if !has_forge() {
        eprintln!("skipping: forge not found in PATH");
        return;
    }
    let (tp_ok, solc_ok, err) =
        check_fixture_with_forge(Path::new("../contracts/fold_evm.cam"));
    assert!(tp_ok, "fold_evm transpiler failed:\n{}", err);
    assert!(solc_ok, "fold_evm forge failed:\n{}", err);
}

// ---------------------------------------------------------------------------
// EVM-13: iterable HashMap end-to-end — transpile + solc.
// ---------------------------------------------------------------------------
//
// This pins the parallel-array maintenance code paths (push on first
// insert, swap-pop on remove, `K[] m_keys` storage emission) against
// the real Solidity compiler. Unit tests in `test_codegen_evm.rs` cover
// the generated text shape; this test is the gate that says "and the
// resulting Solidity actually compiles".

#[test]
fn evm_keys_fixture_transpiles_without_e07() {
    let (ok, err) = check_fixture_transpile_only(Path::new("../contracts/keys_evm.cam"));
    assert!(ok, "keys_evm transpiler failed:\n{}", err);
    assert!(
        !err.contains("[E07]"),
        "keys_evm should not emit any E07 warnings (got:\n{})",
        err
    );
}

#[test]
fn evm_keys_fixture_compiles_with_solc() {
    if !has_forge() {
        eprintln!("skipping: forge not found in PATH");
        return;
    }
    let (tp_ok, solc_ok, err) =
        check_fixture_with_forge(Path::new("../contracts/keys_evm.cam"));
    assert!(tp_ok, "keys_evm transpiler failed:\n{}", err);
    assert!(solc_ok, "keys_evm forge failed:\n{}", err);
}

// ---------------------------------------------------------------------------
// EVM-12 Batch E: action-level `for` lowering — fixture round-trips
// through transpile + solc to confirm the loop body wraps real
// external calls and that the route signature exposes the Vec<address>
// route parameter as `address[] memory`.
// ---------------------------------------------------------------------------

#[test]
fn evm_action_for_fixture_transpiles() {
    let (ok, err) = check_fixture_transpile_only(Path::new("../contracts/airdrop_evm.cam"));
    assert!(ok, "airdrop_evm transpiler failed:\n{}", err);
}

#[test]
fn evm_action_for_fixture_emits_solidity_for_loop_with_send() {
    let out_dir = std::env::temp_dir().join("cambrian-evm-action-for-shape");
    let _ = std::fs::remove_dir_all(&out_dir);
    std::fs::create_dir_all(&out_dir).expect("create temp dir");

    let tp_out = run_transpiler(Path::new("../contracts/airdrop_evm.cam"), &out_dir);
    assert!(
        tp_out.status.success(),
        "transpiler failed:\n{}",
        String::from_utf8_lossy(&tp_out.stderr)
    );

    let sol_path = [out_dir.join("src"), out_dir.clone()]
        .iter()
        .filter_map(|d| std::fs::read_dir(d).ok())
        .flat_map(|rd| rd.filter_map(|e| e.ok()).map(|e| e.path()))
        .find(|p| p.extension().map_or(false, |ext| ext == "sol"))
        .expect("at least one .sol file");
    let body = std::fs::read_to_string(&sol_path).expect("read sol");

    assert!(
        body.contains("address[] memory recipients"),
        "Vec<address> route param must lower to address[] memory:\n{}",
        body
    );
    assert!(
        body.contains("for (uint256 "),
        "action-level for must emit a Solidity for loop:\n{}",
        body
    );
    assert!(
        body.contains("address r = recipients["),
        "loop variable must bind from the Vec<address> route param:\n{}",
        body
    );
    assert!(
        body.contains(".call{value: amount}"),
        "send body must run per iteration with the captured `value`:\n{}",
        body
    );

    let _ = std::fs::remove_dir_all(&out_dir);
}

#[test]
fn evm_action_for_fixture_compiles_with_solc() {
    if !has_forge() {
        eprintln!("skipping: forge not found in PATH");
        return;
    }
    let (tp_ok, solc_ok, err) =
        check_fixture_with_forge(Path::new("../contracts/airdrop_evm.cam"));
    assert!(tp_ok, "airdrop_evm transpiler failed:\n{}", err);
    assert!(solc_ok, "airdrop_evm forge failed:\n{}", err);
}

// ---------------------------------------------------------------------------
// EVM-13 Batch F: iterable-HashMap ordering guarantees.
//
// The contract is documented under PLAN_EVM-13 and EVM_GAPS § 2.8.7:
//
//   1. **Insert order is preserved while keys remain unique.** The
//      maintenance pushes a new key at the tail of `<m>_keys`; no
//      reordering of existing entries.
//   2. **Remove uses swap-pop.** The last key fills the removed slot;
//      the relocated key's reverse-index entry is rewritten so future
//      removes against it are O(1).
//   3. **Re-inserting a removed key appends.** Because `<m>_exists[k]`
//      is cleared on remove, the next insert of `k` runs the
//      append-and-mark path again.
//
// Rather than running the contract, we pin the
// invariants by inspecting the generated Solidity directly: the ordering
// guarantees follow mechanically from the maintenance code we emit.
// The companion `evm_keys_fixture_compiles_with_solc` test still gates
// the full solc round-trip on the same fixture, so we know the emitted
// Solidity is well-formed.
// ---------------------------------------------------------------------------

#[test]
fn evm13_insert_preserves_order_via_tail_push() {
    let out_dir = std::env::temp_dir().join("cambrian-evm-keys-shape-insert");
    let _ = std::fs::remove_dir_all(&out_dir);
    std::fs::create_dir_all(&out_dir).expect("create temp dir");

    let tp_out = run_transpiler(Path::new("../contracts/keys_evm.cam"), &out_dir);
    assert!(tp_out.status.success(),
        "transpiler failed:\n{}", String::from_utf8_lossy(&tp_out.stderr));

    let sol_path = [out_dir.join("src"), out_dir.clone()]
        .iter()
        .filter_map(|d| std::fs::read_dir(d).ok())
        .flat_map(|rd| rd.filter_map(|e| e.ok()).map(|e| e.path()))
        .find(|p| p.extension().map_or(false, |ext| ext == "sol"))
        .expect("sol file");
    let body = std::fs::read_to_string(&sol_path).expect("read sol");

    assert!(
        body.contains("if (!m_balances_exists["),
        "insert must guard the append on the existence flag:\n{}",
        body
    );
    assert!(
        body.contains("m_balances_keys_index[") &&
            body.contains("] = m_balances_keys.length;"),
        "insert must record the index in the reverse map BEFORE the push:\n{}",
        body
    );
    assert!(
        body.contains("m_balances_keys.push("),
        "insert must append the new key at the tail of the parallel array:\n{}",
        body
    );
    assert!(
        body.contains("m_balances_exists[") && body.contains("] = true;"),
        "insert must mark the key as present so re-inserts of the same key are no-ops:\n{}",
        body
    );

    let _ = std::fs::remove_dir_all(&out_dir);
}

#[test]
fn evm13_remove_uses_swap_pop_and_clears_existence_flag() {
    let out_dir = std::env::temp_dir().join("cambrian-evm-keys-shape-remove");
    let _ = std::fs::remove_dir_all(&out_dir);
    std::fs::create_dir_all(&out_dir).expect("create temp dir");

    let tp_out = run_transpiler(Path::new("../contracts/keys_evm.cam"), &out_dir);
    assert!(tp_out.status.success(),
        "transpiler failed:\n{}", String::from_utf8_lossy(&tp_out.stderr));

    let sol_path = [out_dir.join("src"), out_dir.clone()]
        .iter()
        .filter_map(|d| std::fs::read_dir(d).ok())
        .flat_map(|rd| rd.filter_map(|e| e.ok()).map(|e| e.path()))
        .find(|p| p.extension().map_or(false, |ext| ext == "sol"))
        .expect("sol file");
    let body = std::fs::read_to_string(&sol_path).expect("read sol");

    assert!(
        body.contains("m_balances_keys.length - 1"),
        "swap-pop must read the last index of the parallel array:\n{}",
        body
    );
    assert!(
        body.contains("m_balances_keys[") &&
            body.contains("m_balances_keys.pop();"),
        "swap-pop must overwrite the removed slot with the last key and then pop():\n{}",
        body
    );
    assert!(
        body.contains("m_balances_keys_index[") &&
            body.matches("m_balances_keys_index[").count() >= 3,
        "swap-pop must rewrite the reverse-index entry of the relocated key:\n{}",
        body
    );
    assert!(
        body.contains("delete m_balances_exists["),
        "remove must clear the existence flag so re-inserts append at the tail again (Batch F invariant 3):\n{}",
        body
    );
    assert!(
        body.contains("delete m_balances_keys_index["),
        "remove must clear the reverse index for the removed key so future inserts get a fresh slot:\n{}",
        body
    );

    let _ = std::fs::remove_dir_all(&out_dir);
}

#[test]
fn evm13_reinsert_after_remove_takes_append_path() {
    // The append-vs-no-op decision is gated on `m_balances_exists[k]`.
    // Remove deletes that flag, so the next insert of the same key
    // must fall through the same "guarded append" prefix the
    // first-insert path uses. Re-running the insert assertion against
    // the same fixture is sufficient because the generated body for
    // `register` runs unconditionally — it is the existence flag that
    // determines whether the append branch fires per call.
    let out_dir = std::env::temp_dir().join("cambrian-evm-keys-shape-reinsert");
    let _ = std::fs::remove_dir_all(&out_dir);
    std::fs::create_dir_all(&out_dir).expect("create temp dir");

    let tp_out = run_transpiler(Path::new("../contracts/keys_evm.cam"), &out_dir);
    assert!(tp_out.status.success(),
        "transpiler failed:\n{}", String::from_utf8_lossy(&tp_out.stderr));

    let sol_path = [out_dir.join("src"), out_dir.clone()]
        .iter()
        .filter_map(|d| std::fs::read_dir(d).ok())
        .flat_map(|rd| rd.filter_map(|e| e.ok()).map(|e| e.path()))
        .find(|p| p.extension().map_or(false, |ext| ext == "sol"))
        .expect("sol file");
    let body = std::fs::read_to_string(&sol_path).expect("read sol");

    let push_count = body.matches("m_balances_keys.push(").count();
    assert!(
        push_count >= 1,
        "expected at least one push() call in the insert maintenance:\n{}",
        body
    );
    assert!(
        body.contains("delete m_balances_exists["),
        "re-insert path requires that remove clears the existence flag — \
         otherwise the second register() of the same key would silently \
         skip the append:\n{}",
        body
    );

    let _ = std::fs::remove_dir_all(&out_dir);
}

#[test]
fn evm_p0_c_solc_round_trip_erc20_events() {
    if !has_forge() {
        eprintln!("skipping: forge not found in PATH");
        return;
    }
    let (tp_ok, solc_ok, err) =
        check_fixture_with_forge(Path::new("../contracts/erc20_events_evm.cam"));
    assert!(tp_ok, "transpiler failed for erc20_events_evm:\n{}", err);
    assert!(solc_ok, "forge failed for erc20_events_evm:\n{}", err);
}

#[test]
fn evm_sd03_rehearsal_token_events_compile() {
    if !has_forge() {
        eprintln!("skipping: forge not found in PATH");
        return;
    }
    let (tp_ok, solc_ok, err) = check_fixture_with_forge(
        Path::new("../contracts/rehearsal_token_events_evm.cam"),
    );
    assert!(tp_ok, "transpiler failed for rehearsal_token_events_evm:\n{}", err);
    assert!(solc_ok, "forge failed for rehearsal_token_events_evm:\n{}", err);
}

#[test]
fn evm_p0_d_solc_round_trip_erc20_errors() {
    if !has_forge() {
        eprintln!("skipping: forge not found in PATH");
        return;
    }
    let (tp_ok, solc_ok, err) =
        check_fixture_with_forge(Path::new("../contracts/erc20_errors_evm.cam"));
    assert!(tp_ok, "transpiler failed for erc20_errors_evm:\n{}", err);
    assert!(solc_ok, "forge failed for erc20_errors_evm:\n{}", err);
}

#[test]
fn evm_p0_e_solc_round_trip_eth_vault() {
    if !has_forge() {
        eprintln!("skipping: forge not found in PATH");
        return;
    }
    let (tp_ok, solc_ok, err) =
        check_fixture_with_forge(Path::new("../contracts/eth_vault_evm.cam"));
    assert!(tp_ok, "transpiler failed for eth_vault_evm:\n{}", err);
    assert!(solc_ok, "forge failed for eth_vault_evm:\n{}", err);
}

#[test]
fn setup_sh_installs_forge_std_without_git_submodule() {
    let sh = cambrian_transpiler::codegen::evm_test_codegen::generate_setup_sh();
    assert!(
        sh.contains("forge install foundry-rs/forge-std --no-git"),
        "setup.sh must use --no-git so Foundry does not gitlink this repo: {sh}"
    );
    assert!(
        !sh.contains("--root"),
        "--root would make Foundry treat the Cambrian checkout as the install root: {sh}"
    );
}

const EXPECT_PREDICATE_CAM: &str = r#"
entity Counter {
    routes {
        view getCount() -> u64 => [return(m_count)]
        view pair() -> (u64, u64) => [return((m_count, m_spent))]
        bump() => []
    }
    m_count: u64 { in bump() => m_count + 1 }
    m_spent: u64 { in bump() => m_spent }
}

property "holds" for Counter {
    call bump()
    call getCount()
    expect return != 0
    expect return > 0 && m_count >= 1
    expect m_count + 0 == m_count
}

property "too_big" for Counter {
    call bump()
    call getCount()
    expect return > 100
}

property "lens_holds" for Counter {
    call bump()
    call pair()
    expect return.0 > 0
}
"#;

#[test]
fn expect_predicate_forge_test_runs() {
    if !has_forge() {
        eprintln!("skipping expect_predicate_forge_test_runs: forge not found in PATH");
        return;
    }

    let out_dir = unique_out_dir("forge", "expect-pred");
    let _ = std::fs::remove_dir_all(&out_dir);
    std::fs::create_dir_all(&out_dir).expect("create temp dir");
    let cam = out_dir.join("pred.cam");
    std::fs::write(&cam, EXPECT_PREDICATE_CAM).unwrap();

    let tp = run_transpiler(&cam, &out_dir);
    assert!(
        tp.status.success(),
        "transpile failed:\n{}",
        String::from_utf8_lossy(&tp.stderr)
    );
    cambrian_transpiler::codegen::evm_test_codegen::install_forge_std(&out_dir)
        .unwrap_or_else(|e| panic!("{e}"));

    let forge = Command::new("forge")
        .args(["test", "--match-contract", "CounterTest", "-vv", "--root"])
        .arg(&out_dir)
        .output()
        .expect("forge test");
    let log = format!(
        "{}\n{}",
        String::from_utf8_lossy(&forge.stdout),
        String::from_utf8_lossy(&forge.stderr)
    );
    let _ = std::fs::remove_dir_all(&out_dir);
    assert!(
        log.contains("[PASS] test_holds()"),
        "true predicate must pass forge:\n{log}"
    );
    assert!(
        log.contains("[PASS] test_lens_holds()"),
        "tuple lens predicate must pass forge:\n{log}"
    );
    assert!(
        log.contains("[FAIL") && log.contains("test_too_big"),
        "false predicate must fail forge:\n{log}"
    );
    assert!(
        log.contains("expect predicate failed"),
        "false predicate must fail inside assertTrue, not at compile time:\n{log}"
    );
}

/// Record literals written directly in value positions compile and run on Forge and
/// build on Lean (`tests/fixtures/record_positions`).
#[test]
fn record_value_positions_execute() {
    if fixture_exec::require_forge("record_positions") {
        let dir = fixture_exec::scratch_copy("record_positions", "evm");
        fixture_exec::transpile(&dir, "project.yaml");
        let build = dir.join("build");
        fixture_exec::prepare_forge(&build, "record_positions", &[]);
        let log = fixture_exec::assert_forge_passes(&build, &["-vv"]);
        assert!(log.contains("1 passed"), "{log}");
    }
    if fixture_exec::require_lake("record_positions") {
        let dir = fixture_exec::scratch_copy("record_positions", "lean");
        fixture_exec::transpile(&dir, "lean.yaml");
        fixture_exec::assert_lake_builds(&dir.join("build-lean"));
    }
}

/// `==` / `!=` on records, payload enums, options, strings and arrays lower to
/// structural comparisons that compile and agree with the Foundry expectations
/// (`tests/fixtures/structural_equality`), and the fixture builds on Lean.
#[test]
fn structural_equality_executes() {
    if fixture_exec::require_forge("structural_equality") {
        let dir = fixture_exec::scratch_copy("structural_equality", "evm");
        fixture_exec::transpile(&dir, "project.yaml");
        let build = dir.join("build");
        let sol = std::fs::read_to_string(build.join("src/_structural_equality_project.sol"))
            .expect("project Solidity file");
        assert!(
            sol.contains("function _cam_eq_K(K memory a, K memory b) pure returns (bool) {\n    if (a.tag != b.tag) return false;"),
            "payload enums compare the tag first:\n{sol}"
        );
        assert!(
            sol.contains("function _cam_eq_L(L memory a, L memory b) internal pure returns (bool)"),
            "entity-local records get a helper inside the contract:\n{sol}"
        );
        assert!(sol.contains("return _cam_eq_P(m_p, P({a: x, b: false}));"), "{sol}");
        fixture_exec::prepare_forge(&build, "structural_equality", &[]);
        let log = fixture_exec::assert_forge_passes(&build, &["-vv"]);
        assert!(log.contains("31 passed"), "{log}");
    }
    if fixture_exec::require_lake("structural_equality") {
        let dir = fixture_exec::scratch_copy("structural_equality", "lean");
        fixture_exec::transpile(&dir, "lean.yaml");
        fixture_exec::assert_lake_builds(&dir.join("build-lean"));
        fixture_exec::assert_spec_decides(&dir.join("build-lean"), "Cambrian/Generated/ProbeSpec.lean");
    }
}

#[test]
fn literal_let_typing_executes() {
    if fixture_exec::require_forge("literal_let_typing") {
        let dir = fixture_exec::scratch_copy("literal_let_typing", "evm");
        fixture_exec::transpile(&dir, "project.yaml");
        let build = dir.join("build");
        let sol = std::fs::read_to_string(build.join("src/_literal_let_typing_project.sol"))
            .expect("project Solidity file");
        assert!(sol.contains("return _toUint64(uint256(uint160(a)));"), "{sol}");
        fixture_exec::prepare_forge(&build, "literal_let_typing", &[]);
        let log = fixture_exec::assert_forge_passes(&build, &["-vv"]);
        assert!(log.contains("9 passed"), "{log}");
    }
    if fixture_exec::require_lake("literal_let_typing") {
        let dir = fixture_exec::scratch_copy("literal_let_typing", "lean");
        fixture_exec::transpile(&dir, "lean.yaml");
        fixture_exec::assert_lake_builds(&dir.join("build-lean"));
    }
}

#[test]
fn test_call_context_is_the_actual_caller_and_subject() {
    if !fixture_exec::require_forge("foundry_call_context") {
        return;
    }
    let dir = fixture_exec::scratch_copy("foundry_call_context", "evm");
    fixture_exec::transpile(&dir, "project.yaml");
    let build = dir.join("build");
    let suite = std::fs::read_to_string(build.join("test/Box.t.sol")).expect("Box suite");
    assert!(suite.contains("_box.pay(address(_box));"), "{suite}");
    assert!(!suite.contains("vm.deal(address(this), 5)"), "{suite}");
    let fresh = std::fs::read_to_string(build.join("test/Fresh.t.sol")).expect("Fresh suite");
    assert!(fresh.contains("deployFresh(_cambrianFactory.predictFresh(), address(this))"), "{fresh}");
    fixture_exec::prepare_forge(&build, "foundry_call_context", &[]);
    let log = fixture_exec::assert_forge_passes(&build, &["-vv"]);
    assert!(log.contains("8 tests passed, 0 failed"), "{log}");
}

#[test]
fn effects_are_the_exact_outgoing_calls() {
    if !fixture_exec::require_forge("foundry_effects") {
        return;
    }
    let dir = fixture_exec::scratch_copy("foundry_effects", "evm");
    fixture_exec::transpile(&dir, "project.yaml");
    let build = dir.join("build");
    fixture_exec::prepare_forge(&build, "foundry_effects", &[]);
    let log = fixture_exec::assert_forge_passes(&build, &["-vv"]);
    assert!(log.contains("6 passed"), "{log}");

    let dir = fixture_exec::scratch_copy("foundry_effects", "wrong");
    let cam = dir.join("foundry_effects.cam");
    let src = std::fs::read_to_string(&cam).unwrap();
    let wrong = [
        ("expect effects [deploy Child(1, 7)]", "expect effects []"),
        ("expect effects [hit(5) ~> Peer.address()]", "expect effects [hit(6) ~> Peer.address()]"),
        ("expect effects [.., hit(3) ~> Peer.address()]", "expect effects [.., hit(3) ~> Peer.address(), hit(4) ~> Peer.address()]"),
        ("expect effects [hit(2) ~> Peer.address(), ~> 0x00000000000000000000000000000000000000d1 as address,",
         "expect effects [~> 0x00000000000000000000000000000000000000d1 as address, hit(2) ~> Peer.address(),"),
    ];
    let mut src = src;
    for (from, to) in wrong {
        assert!(src.contains(from), "{from}");
        src = src.replacen(from, to, 1);
    }
    std::fs::write(&cam, src).unwrap();
    fixture_exec::transpile(&dir, "project.yaml");
    let build = dir.join("build");
    fixture_exec::prepare_forge(&build, "foundry_effects", &[]);
    let out = std::process::Command::new("forge").arg("test").current_dir(&build).output().expect("forge");
    let log = String::from_utf8_lossy(&out.stdout);
    assert!(!out.status.success(), "{log}");
    assert!(log.contains("2 passed; 4 failed"), "{log}");
    assert_eq!(log.matches("effect mismatch: destination, message, order or count").count() >= 4, true, "{log}");
}

#[test]
fn typed_reverts_match_the_exact_revert_data() {
    if !fixture_exec::require_forge("foundry_typed_reverts") {
        return;
    }
    let dir = fixture_exec::scratch_copy("foundry_typed_reverts", "evm");
    fixture_exec::transpile(&dir, "project.yaml");
    let build = dir.join("build");
    fixture_exec::prepare_forge(&build, "foundry_typed_reverts", &[]);
    let log = fixture_exec::assert_forge_passes(&build, &["-vv"]);
    assert!(log.contains("8 passed") && log.contains("2 passed"), "{log}");

    let dir = fixture_exec::scratch_copy("foundry_typed_reverts", "wrong");
    let cam = dir.join("foundry_typed_reverts.cam");
    let mut src = std::fs::read_to_string(&cam).unwrap();
    let wrong = [
        ("expect throw TooBig(10, 11)", "expect throw TooBig(10, 12)".to_string()),
        ("expect throw TooLow(2, 1)", "expect throw TooLow(2, 0)".to_string()),
        ("expect throw WrongKind(Kind::Large)", "expect throw WrongKind(Kind::Small)".to_string()),
        ("call div(0)\n    expect panic 0x12", "call div(0)\n    expect panic 0x11".to_string()),
        ("call add(100)\n    expect panic 0x11", "call add(100)\n    expect panic 0x12".to_string()),
        ("expect throw TooBig(10, v)", "expect throw TooBig(11, v)".to_string()),
        (
            "expect throw Refused(msg::sender, 0x0000000000000000000000000000000000000000000000000000000000000007)",
            "expect throw Refused(msg::sender, 0x0000000000000000000000000000000000000000000000000000000000000008)".to_string(),
        ),
        ("deploy g = Gate(300)\n    expect throw TooMany(100, 300)", "deploy g = Gate(300)\n    expect throw TooMany(100, 301)".to_string()),
        ("call constructor(300)\n    expect throw TooMany(100, 300)", "call constructor(300)\n    expect throw TooMany(99, 300)".to_string()),
    ];
    for (from, to) in wrong {
        assert!(src.contains(from), "{from}");
        src = src.replacen(from, &to, 1);
    }
    std::fs::write(&cam, src).unwrap();
    fixture_exec::transpile(&dir, "project.yaml");
    let build = dir.join("build");
    fixture_exec::prepare_forge(&build, "foundry_typed_reverts", &[]);
    let out = std::process::Command::new("forge").arg("test").current_dir(&build).output().expect("forge");
    let log = String::from_utf8_lossy(&out.stdout);
    assert!(!out.status.success(), "{log}");
    assert!(log.contains("0 passed; 8 failed") && log.contains("1 passed; 1 failed"), "{log}");
}

/// `error` and `event` declarations take no data location, so `String` and `Vec`
/// parameters compile; the `String` payload is part of the exact revert data.
#[test]
fn reference_type_error_and_event_parameters_compile() {
    if !fixture_exec::require_forge("sol_reference_type_decls") {
        return;
    }
    let dir = fixture_exec::scratch_copy("sol_reference_type_decls", "evm");
    fixture_exec::transpile(&dir, "project.yaml");
    let build = dir.join("build");
    let sol = std::fs::read_to_string(build.join("src/_sol_reference_type_decls_project.sol")).unwrap();
    for decl in [
        "event Logged(string reason, uint64[] codes);",
        "error Rejected(string reason, uint64[] codes);",
        "event Noted(string note, uint64[] codes);",
        "error Refused(string note);",
    ] {
        assert!(sol.contains(decl), "{decl}\n{sol}");
    }
    fixture_exec::prepare_forge(&build, "sol_reference_type_decls", &[]);
    let log = fixture_exec::assert_forge_passes(&build, &["-vv"]);
    assert!(log.contains("2 passed"), "{log}");

    let dir = fixture_exec::scratch_copy("sol_reference_type_decls", "wrong");
    let cam = dir.join("sol_reference_type_decls.cam");
    let src = std::fs::read_to_string(&cam).unwrap();
    assert!(src.contains("expect throw Refused(\"hi\")"));
    std::fs::write(&cam, src.replacen("expect throw Refused(\"hi\")", "expect throw Refused(\"ho\")", 1)).unwrap();
    fixture_exec::transpile(&dir, "project.yaml");
    let build = dir.join("build");
    fixture_exec::prepare_forge(&build, "sol_reference_type_decls", &[]);
    let out = std::process::Command::new("forge").arg("test").current_dir(&build).output().expect("forge");
    let log = String::from_utf8_lossy(&out.stdout);
    assert!(log.contains("1 passed; 1 failed"), "{log}");
}

/// An inner map `m[k]` passed to a pure fn is the storage row with its
/// `m_inner_exists[k]` companion (C38); the legacy path printed `return 0;`.
#[test]
fn inner_map_argument_of_a_pure_fn_reads_storage() {
    if !fixture_exec::require_forge("nested_map_pure_arg") {
        return;
    }
    let dir = fixture_exec::scratch_copy("nested_map_pure_arg", "evm");
    fixture_exec::transpile(&dir, "project.yaml");
    let build = dir.join("build");
    let sol = std::fs::read_to_string(build.join("src/_nested_map_pure_arg_project.sol")).unwrap();
    assert!(
        sol.contains("return get_allowance(m_allowances[_cam_tmp0], m_allowances_inner_exists[_cam_tmp0], spender);"),
        "{sol}"
    );
    fixture_exec::prepare_forge(&build, "nested_map_pure_arg", &[]);
    let log = fixture_exec::assert_forge_passes(&build, &["-vv"]);
    assert!(log.contains("2 passed"), "{log}");
}

#[test]
fn map_result_and_nested_map_parameter_of_a_pure_fn() {
    if fixture_exec::require_forge("nested_map_pure_fn") {
        let dir = fixture_exec::scratch_copy("nested_map_pure_fn", "evm");
        fixture_exec::transpile(&dir, "project.yaml");
        let build = dir.join("build");
        let sol =
            std::fs::read_to_string(build.join("src/_nested_map_pure_fn_project.sol")).unwrap();
        for line in [
            "function row(mapping(address => mapping(address => uint256)) storage m, address owner) view returns (mapping(address => uint256) storage) {",
            "return row(m_allowances, msg.sender)[spender];",
            "return pick(m_allowances, m_default, owner, c)[spender];",
            "return (held(m, m_exists, m_inner_exists, owner, spender) ? m[owner][spender] : uint256(0));",
            "return amount(m_allowances, m_allowances_exists, m_allowances_inner_exists, owner, spender);",
        ] {
            assert!(sol.contains(line), "missing `{line}`:\n{sol}");
        }
        fixture_exec::prepare_forge(&build, "nested_map_pure_fn", &[]);
        let log = fixture_exec::assert_forge_passes(&build, &["-vv"]);
        assert!(log.contains("4 passed"), "{log}");
    }
    let dir = fixture_exec::scratch_copy("nested_map_pure_fn", "lean");
    fixture_exec::transpile(&dir, "lean.yaml");
    let lean_dir = dir.join("build-lean");
    let routes =
        std::fs::read_to_string(lean_dir.join("Cambrian/Generated/AllowancesRoutes.lean")).unwrap();
    assert!(
        routes.contains(
            "(Cambrian.AddressMap.lookup (Cambrian.Generated.Pure.row s₀.m_allowances ctx.sender) spender |>.get!)"
        ),
        "{routes}"
    );
    if fixture_exec::require_lake("nested_map_pure_fn") {
        fixture_exec::assert_lake_builds(&lean_dir);
        fixture_exec::assert_proofs_check(&lean_dir, &dir.join("Values.lean"));
    }
}

#[test]
fn iterator_chains_collect_into_a_fresh_array() {
    if fixture_exec::require_forge("iter_chain_collect") {
        let dir = fixture_exec::scratch_copy("iter_chain_collect", "evm");
        fixture_exec::transpile(&dir, "project.yaml");
        let build = dir.join("build");
        let sol =
            std::fs::read_to_string(build.join("src/_iter_chain_collect_project.sol")).unwrap();
        for line in [
            "uint256 _cam_tmp5 = _cam_tmp3++;",
            "assembly (\"memory-safe\") { mstore(_cam_tmp1, _cam_tmp2) }",
        ] {
            assert!(sol.contains(line), "missing `{line}`:\n{sol}");
        }
        fixture_exec::prepare_forge(&build, "iter_chain_collect", &[]);
        let log = fixture_exec::assert_forge_passes(&build, &["-vv"]);
        assert!(log.contains("4 passed"), "{log}");
    }
    if fixture_exec::require_lake("iter_chain_collect") {
        let dir = fixture_exec::scratch_copy("iter_chain_collect", "lean");
        fixture_exec::transpile(&dir, "lean.yaml");
        fixture_exec::assert_lake_builds(&dir.join("build-lean"));
    }
}

#[test]
fn route_pattern_lets_literals_and_platform_notes() {
    if !fixture_exec::require_forge("route_let_patterns") {
        return;
    }
    let dir = fixture_exec::scratch_copy("route_let_patterns", "evm");
    fixture_exec::transpile(&dir, "project.yaml");
    let build = dir.join("build");
    let sol = std::fs::read_to_string(build.join("src/_route_let_patterns_project.sol")).unwrap();
    for line in [
        "require(o.tag == Option_uint64_Tag.Some, \"let some on None\");",
        "require(!(_cam_tmp0.tag == Option_uint64_Tag.Some), \"let none on Some\");",
        "uint64[] memory _cam_tmp0 = new uint64[](3);",
        "return abi.encodePacked(sha256(bytes(s)));",
        "return (gasleft() > 0);",
        "// EVM: gosh::commit() — no-op on EVM",
    ] {
        assert!(sol.contains(line), "missing `{line}`:\n{sol}");
    }
    fixture_exec::prepare_forge(&build, "route_let_patterns", &[]);
    let log = fixture_exec::assert_forge_passes(&build, &["-vv"]);
    assert!(log.contains("5 passed"), "{log}");
}

#[test]
fn route_actions_read_entry_and_committed_versions() {
    if !fixture_exec::require_forge("drain_entry") {
        return;
    }
    let dir = fixture_exec::scratch_copy("drain_entry", "evm");
    fixture_exec::transpile(&dir, "project.yaml");
    let build = dir.join("build");
    let sol = std::fs::read_to_string(build.join("src/_drain_entry_project.sol")).unwrap();
    for line in [
        "uint256 _entry_m_total = m_total;",
        "uint256 viaLet = _entry_m_total;",
        "IToken(_cam_tmp0).transfer(_entry_m_total);",
        "IToken(_cam_tmp1).transfer(viaLet);",
        "return next_m_total;",
        "return _entry_m_total;",
    ] {
        assert!(sol.contains(line), "missing `{line}`:\n{sol}");
    }
    fixture_exec::prepare_forge(&build, "drain_entry", &[]);
    let log = fixture_exec::assert_forge_passes(&build, &["-vv"]);
    assert!(log.contains("2 passed"), "{log}");
}

#[test]
fn reentrant_callee_write_survives_and_is_read_at_the_next_phase() {
    if !fixture_exec::require_forge("reentrant_callee") {
        return;
    }
    let dir = fixture_exec::scratch_copy("reentrant_callee", "evm");
    fixture_exec::transpile(&dir, "project.yaml");
    let build = dir.join("build");
    let sol = std::fs::read_to_string(build.join("src/_reentrant_callee_project.sol")).unwrap();
    let flat = &sol[sol.find("function pokeFlat() external returns (uint256) {").unwrap()..];
    let flat = &flat[..flat.find("\n    }\n").unwrap()];
    assert!(flat.contains("return _entry_m_count;"), "{flat}");
    let phased = &sol[sol.find("function pokePhased() external returns (uint256) {").unwrap()..];
    let phased = &phased[..phased.find("\n    }\n").unwrap()];
    assert!(phased.contains("return m_count;"), "{phased}");
    fixture_exec::prepare_forge(&build, "reentrant_callee", &[]);
    let log = fixture_exec::assert_forge_passes(&build, &["-vv"]);
    assert!(log.contains("2 passed"), "{log}");
}

/// `evm::encodeCall` (P12a): the generated contract and pure function return
/// the bytes `cast calldata` gives for the same arguments.
#[test]
fn encode_call_matches_cast_calldata_under_forge() {
    if !fixture_exec::require_forge("encode_call") {
        return;
    }
    let dir = fixture_exec::scratch_copy("encode_call", "evm");
    fixture_exec::transpile(&dir, "project.evm.yaml");
    let build = dir.join("build");
    fixture_exec::prepare_forge(&build, "encode_call", &["Calls.t.sol"]);
    let log = fixture_exec::assert_forge_passes(&build, &["-vv"]);
    assert!(log.contains("5 passed"), "{log}");
}

/// Packed `evm::sha256` (P12b): the contract and a pure fn give the digests
/// the `lean_sha256` Lean proofs state.
#[test]
fn sha256_digests_match_the_lean_fixture_under_forge() {
    if !fixture_exec::require_forge("lean_sha256") {
        return;
    }
    let dir = fixture_exec::scratch_copy("lean_sha256", "evm");
    fixture_exec::transpile(&dir, "project.evm.yaml");
    let build = dir.join("build");
    fixture_exec::prepare_forge(&build, "lean_sha256", &["Digests.t.sol"]);
    let log = fixture_exec::assert_forge_passes(&build, &["-vv"]);
    assert!(log.contains("6 passed"), "{log}");
}

/// Upgradeable entities (P12c, SL-24): proxies at the predicted addresses,
/// attested `evm::upgradeTo` (code hash, UUID, storage-layout fingerprint),
/// ERC-1822 `evm::upgradeToAndCall` with a migration call (`Upgrade.t.sol`,
/// 19), and the generated tests and invariants behind the proxies (9).
#[test]
fn upgradeable_entities_under_forge() {
    if !fixture_exec::require_forge("upgradeable") {
        return;
    }
    let dir = fixture_exec::scratch_copy("upgradeable", "evm");
    fixture_exec::transpile(&dir, "project.yaml");
    let build = dir.join("build");
    fixture_exec::prepare_forge(&build, "upgradeable", &["Upgrade.t.sol"]);
    let log = fixture_exec::assert_forge_passes(&build, &["-vv"]);
    assert!(log.contains("28 tests passed, 0 failed"), "{log}");
}

/// The attested storage-layout fingerprint is built from the transpiler's
/// layout model; solc's own layout (`forge inspect … storageLayout`) of each
/// upgradeable entity must agree with it slot for slot, or the fingerprint
/// could call two different layouts equal.
#[test]
fn upgradeable_layout_model_matches_solc() {
    if !fixture_exec::require_forge("upgradeable") {
        return;
    }
    let dir = fixture_exec::scratch_copy("upgradeable", "evm-layout");
    fixture_exec::transpile(&dir, "project.yaml");
    let build = dir.join("build");
    let project = cambrian_transpiler::project::Project::load(&dir.join("project.yaml")).expect("load fixture");
    for name in ["Vault", "VaultV2", "VaultWide", "Registry", "Ledger", "LedgerV2"] {
        let out = Command::new("forge")
            .args(["inspect", name, "storageLayout", "--json"])
            .current_dir(&build)
            .output()
            .expect("run forge inspect");
        assert!(out.status.success(), "forge inspect {name}: {}", String::from_utf8_lossy(&out.stderr));
        let json: serde_json::Value = serde_json::from_slice(&out.stdout).expect("storage layout json");
        let solc: Vec<(String, u64, u64)> = json["storage"]
            .as_array()
            .expect("storage array")
            .iter()
            .map(|s| {
                (
                    s["label"].as_str().unwrap().to_string(),
                    s["slot"].as_str().unwrap().parse().unwrap(),
                    s["offset"].as_u64().unwrap(),
                )
            })
            .collect();
        let entity = project.merged.entities.iter().find(|e| e.name == name).expect("entity");
        let model: Vec<(String, u64, u64)> =
            cambrian_transpiler::codegen::storage_layout::compute_layout_upgradeable(entity, &project.merged)
                .slots
                .into_iter()
                .map(|s| (s.name, s.slot, s.offset as u64))
                .collect();
        assert_eq!(model, solc, "{name}: layout model differs from solc");
    }
}

/// An invariant reading an element of a `Vec` member runs in the entity's
/// test-only harness: the array is internal, so there is no `m_items(i)`
/// getter for the test contract to call (it used to print one, which solc
/// rejected).
#[test]
fn vec_member_element_check_runs_in_the_harness() {
    if !fixture_exec::require_forge("vec_member_index") {
        return;
    }
    let dir = fixture_exec::scratch_copy("vec_member_index", "evm");
    fixture_exec::transpile(&dir, "project.yaml");
    let build = dir.join("build");
    let test = std::fs::read_to_string(build.join("test/Invariant_Bag_first_item_bounded.t.sol")).unwrap();
    assert!(test.contains("Bag_CamHarness(payable(address(_bag)))._cam_inv_first_item_bounded_0()"), "{test}");
    assert!(!test.contains("_bag.m_items("), "{test}");
    fixture_exec::prepare_forge(&build, "vec_member_index", &[]);
    let log = fixture_exec::assert_forge_passes(&build, &["-vv"]);
    assert!(log.contains("1 passed"), "{log}");
}

/// A `test` step has no harness, so it refuses an element of a `Vec` member
/// (X01) instead of printing a getter solc rejects.
#[test]
fn vec_member_element_in_a_test_step_is_x01() {
    let src = std::fs::read_to_string(fixture_exec::fixture_dir("vec_member_index").join("Bag.cam")).unwrap()
        + "\ntest \"first item\" for Bag {\n    call constructor()\n    call put(5)\n    expect m_items[0] == 5\n}\n";
    let mut program = cambrian_transpiler::ProgramParser::new().parse(&src).expect("parse");
    cambrian_transpiler::ast::normalize_program_types(&mut program);
    let diags = cambrian_transpiler::validate::check_target_compat(&program, cambrian_transpiler::target::Target::Evm, true);
    assert!(
        diags.iter().any(|d| d.code == "X01" && d.message.contains("an element of a `Vec` member")),
        "{diags:?}"
    );
}

/// The generated `deploy` profile keeps the `upgradeable` fixture's factory
/// initcode under EIP-3860, and so does the default profile now that it
/// compiles with via-IR and the optimizer too (without the optimizer it was
/// 50,619 B, over the limit).
#[test]
fn deploy_profile_keeps_the_factory_under_eip3860() {
    if !fixture_exec::require_forge("upgradeable") {
        return;
    }
    let dir = fixture_exec::scratch_copy("upgradeable", "evm-deploy");
    fixture_exec::transpile(&dir, "project.yaml");
    let build = dir.join("build");
    let toml = std::fs::read_to_string(build.join("foundry.toml")).unwrap();
    assert!(toml.contains("[profile.deploy]\nsrc = \"src\"\nout = \"out\"\nlibs = [\"lib\"]\nsolc_version = \"0.8.24\"\nevm_version = \"prague\"\noptimizer = true\n"), "{toml}");
    fixture_exec::prepare_forge(&build, "upgradeable", &[]);
    let sizes = |profile: &str| {
        let out = Command::new("forge")
            .args(["build", "--sizes"])
            .env("FOUNDRY_PROFILE", profile)
            .current_dir(&build)
            .output()
            .expect("run forge build --sizes");
        (out.status.success(), format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr)))
    };
    let (ok, log) = sizes("deploy");
    assert!(ok, "deploy profile exceeds a size limit:\n{log}");
    let (ok, log) = sizes("default");
    assert!(ok, "the default profile (via-IR, optimizer) exceeds a size limit:\n{log}");
}

// ---------------------------------------------------------------------------
// Name hygiene (ported from cambrian-hardening, see
// `docs/review/cambrian-hardening/test-port/`): a source name never collides
// with a Solidity keyword, with another source name after escaping, or with a
// name the compiler generates. Each case is a project under
// `fixtures/evm_name_hygiene/` whose generated Solidity must compile, plus an
// oracle (or the generated Foundry tests) that checks the values behind the
// names.
// ---------------------------------------------------------------------------

/// Transpile `evm_name_hygiene/<case>`, add its oracle probes, run
/// `forge test`, and require exactly `passed` passing tests and no failure.
fn name_hygiene_case(case: &str, probes: &[&str], passed: usize) {
    let fixture = format!("evm_name_hygiene/{case}");
    if !fixture_exec::require_forge(&fixture) {
        return;
    }
    let dir = fixture_exec::scratch_copy(&fixture, "forge");
    fixture_exec::transpile(&dir, "project.yaml");
    let build = dir.join("out");
    fixture_exec::prepare_forge(&build, &fixture, probes);
    let log = fixture_exec::assert_forge_passes(&build, &["-vv"]);
    let ran: usize = log
        .lines()
        .filter_map(|l| l.trim().strip_prefix("Suite result: ok. "))
        .filter_map(|l| l.split(" passed").next()?.parse::<usize>().ok())
        .sum();
    assert_eq!(ran, passed, "{case}: expected {passed} passing tests:\n{log}");
}

/// Escaped keywords and their underscore neighbours stay distinct route
/// parameters and locals (`sum(after, _after)`).
#[test]
fn name_hygiene_source_binders() {
    name_hygiene_case("binders", &["SourceBinderOracle.t.sol"], 4);
}

/// Record fields spelled like Solidity keywords or type names (`after`,
/// `bytes32`, `fixed128x18`) next to their underscore neighbours.
#[test]
fn name_hygiene_record_fields() {
    name_hygiene_case("record_fields", &["RecordFieldOracle.t.sol"], 4);
}

/// Source pure functions named like the checked-conversion helpers
/// (`_toUint64`, `_camI2U`, `_cam_sum_uint64`) keep their meaning; the
/// compiler's helpers move aside.
#[test]
fn name_hygiene_numeric_helpers() {
    name_hygiene_case("numeric_helpers", &["NumericHelperNamesOracle.t.sol"], 6);
}

/// Source pure functions named like the wrapping helpers (`_wadd`, ...).
#[test]
fn name_hygiene_wrapping_helpers() {
    name_hygiene_case("wrapping_helpers", &["WrappingHelperNamesOracle.t.sol"], 6);
}

/// A source library named like a foreign-constant library (`__cam_const_Token`).
#[test]
fn name_hygiene_constant_libraries() {
    // 4 oracle tests, plus the fixture's own generated test and invariant suites.
    name_hygiene_case("constant_libraries", &["ForeignConstantNamesOracle.t.sol"], 8);
}

/// Test locals and fuzz parameters spelled like Solidity keywords
/// (`partial`, `reference`, `final`).
#[test]
fn name_hygiene_test_locals() {
    name_hygiene_case("test_locals", &[], 3);
}

/// Names the Foundry generator makes: test functions of tests whose names
/// sanitize alike, a route named `default`, multi-instance action wrappers
/// (`a.b_c` / `a_b.c`), constants of two entities in one invariant contract,
/// two `expect effects` after one call, and temporaries of two predicates.
#[test]
fn name_hygiene_generated_test_names() {
    name_hygiene_case("test_names", &[], 10);
}

// ---------------------------------------------------------------------------
// Generated Foundry tests (hardening port, slice S2): each project of
// `fixtures/evm_generated_tests/<case>` builds and its suites pass.
// ---------------------------------------------------------------------------

/// Sum of `Suite result: ok. N passed` over a forge log.
fn forge_passed(log: &str) -> usize {
    log.lines()
        .filter_map(|l| l.trim().strip_prefix("Suite result: ok. "))
        .filter_map(|l| l.split(" passed").next()?.parse::<usize>().ok())
        .sum()
}

/// Transpiles each `(project, passing tests)` of the case (`<project>.yaml`,
/// output in `out_<project>`) and runs its Foundry suites.
fn generated_tests_case(case: &str, projects: &[(&str, usize)]) {
    let fixture = format!("evm_generated_tests/{case}");
    if !fixture_exec::require_forge(&fixture) {
        return;
    }
    let dir = fixture_exec::scratch_copy(&fixture, "forge");
    for (project, passed) in projects {
        fixture_exec::transpile(&dir, &format!("{project}.yaml"));
        let build = dir.join(format!("out_{project}"));
        fixture_exec::prepare_forge(&build, &fixture, &[]);
        let log = fixture_exec::assert_forge_passes(&build, &["-vv"]);
        assert_eq!(forge_passed(&log), *passed, "{case}/{project}: expected {passed} passing tests:\n{log}");
    }
}

/// The case's `<project>.cam` with `from` replaced by `to` must transpile
/// and fail its Foundry suites naming `needle`.
fn generated_tests_mutant(case: &str, project: &str, from: &str, to: &str, needle: &str) {
    let fixture = format!("evm_generated_tests/{case}");
    if !fixture_exec::require_forge(&fixture) {
        return;
    }
    let dir = fixture_exec::scratch_copy(&fixture, "mutant");
    let src = dir.join(format!("{project}.cam"));
    let text = std::fs::read_to_string(&src).expect("read source");
    assert!(text.contains(from), "{case}/{project}: mutation anchor `{from}` not found");
    std::fs::write(&src, text.replacen(from, to, 1)).expect("write mutant");
    fixture_exec::transpile(&dir, &format!("{project}.yaml"));
    let build = dir.join(format!("out_{project}"));
    fixture_exec::prepare_forge(&build, &fixture, &[]);
    fixture_exec::assert_forge_fails_with(&build, &[], needle);
}

/// `with { identity: v }` deploys the subject with the pinned identity in each
/// body (no `setUp` instance); unpinned bodies keep the defaults.
#[test]
fn generated_tests_identity_pins() {
    generated_tests_case("identity_pins", &[("defaults", 2), ("identity", 3), ("pinned_and_unpinned", 2)]);
}

/// `receive` / `fallback` are reached by low-level calls (empty calldata,
/// one zero byte) from test steps and invariant handlers, and
/// `sys { origin }` sets `tx.origin` with the prank.
#[test]
fn generated_tests_special_entrypoints() {
    generated_tests_case("special_entrypoints", &[("special_entrypoints", 5)]);
}

/// A wrong `receive` body fails the same suite.
#[test]
fn generated_tests_special_entrypoints_reject_a_wrong_receive() {
    generated_tests_mutant(
        "special_entrypoints",
        "special_entrypoints",
        "in receive()=>m_received+1",
        "in receive()=>m_received+2",
        "m_received mismatch",
    );
}

/// Constructor bootstraps: a fuzz property that constructs from its own
/// parameters is not hoisted into `setUp`.
#[test]
fn generated_tests_bootstrap() {
    generated_tests_case(
        "bootstrap",
        &[("ordinary_hash_control", 1), ("physical_neighbors", 2), ("runtime_bootstrap", 2)],
    );
}

/// Fuzz prologue order: bounds, then the deploy when a pin reads a fuzz
/// parameter, then the `let`s an `assume` reads, then the assumes; `std`
/// helpers the test calls are declared in the test file.
#[test]
fn generated_tests_fuzz_prologue() {
    generated_tests_case("fuzz_prologue", &[("assumptions", 5), ("computed_bounds", 2)]);
}

/// Invariant checks that run in the entity harness keep the storage they
/// read: a map's key array for a library fold, its existence sidecar for
/// `exists`, and the wrapping helper the check calls.
#[test]
fn generated_tests_invariant_storage() {
    generated_tests_case("invariant_storage", &[("map_exists", 1), ("wrapping_control", 1), ("wrapping_demand", 1)]);
}

/// Keyword-named symbols with identity pins (`lean_name_hygiene`, EVM project).
#[test]
fn generated_tests_lean_name_hygiene() {
    generated_tests_case("lean_name_hygiene", &[("names", 1)]);
}

/// `expect return` of records, nested records with `Option`, payload enum
/// and `Vec` fields, a tuple element and a `Vec<u64>` compare structurally.
#[test]
fn generated_tests_structural_returns() {
    generated_tests_case("structural_returns", &[("structural_returns", 4)]);
}

/// One differing `Vec` element in the expected record fails the comparison.
#[test]
fn generated_tests_structural_returns_reject_a_wrong_value() {
    generated_tests_mutant(
        "structural_returns",
        "structural_returns",
        "let e = Outer{f:Flags{mode:Mode::On,n:4},s:\"x\",v:array(4,4)",
        "let e = Outer{f:Flags{mode:Mode::On,n:4},s:\"x\",v:array(4,5)",
        "test 'outer': return value mismatch",
    );
}

// Slice S3: the rest of the generated-test defects from the hardening sweep.

/// `Address<E>` parameters of properties, invariant actions and events are
/// typed addresses (they printed as `bytes`).
#[test]
fn generated_tests_spec_param_types() {
    generated_tests_case("spec_param_types", &[("payout", 1), ("tip", 2), ("typed_zero", 1)]);
}

/// Storage seeds write each value as its slot holds it: `bool` map values,
/// addresses wider than 128 bits in a packed slot, signed integers, `bytesN`
/// and enums at their own width.
#[test]
fn generated_tests_storage_seeds() {
    generated_tests_case("storage_seeds", &[("map_bool", 1), ("packed_bools", 3), ("packed_pins", 2)]);
}

/// An integer converts to `bytes32` through `uint256`; a `bytes32` argument
/// is not converted again.
#[test]
fn generated_tests_bytes32_values() {
    generated_tests_case("bytes32_values", &[("mixed", 1)]);
}

/// Deploy flow: a failed deploy keeps the subject, a redeploy expected to
/// revert keeps the instance, `setUp` deploys no instance when every body
/// constructs its own or default arguments would be visible, a constructor
/// call is hoisted only when every body would make it, and call arguments
/// that read members are evaluated before `expectRevert`.
#[test]
fn generated_tests_deploy_flow() {
    generated_tests_case(
        "deploy_flow",
        &[("body_owned", 4), ("failed_peer", 12), ("guarded_setup", 3), ("mixed_bootstrap", 4), ("source_member", 8)],
    );
}

/// `msg { value }` before a deploy is the deploy's value; a zero value on a
/// non-payable route is no `{value: ..}`.
#[test]
fn generated_tests_deploy_values() {
    generated_tests_case("deploy_values", &[("deploy_values", 2)]);
}

/// The harness subclass of an entity with a payable `receive`.
#[test]
fn generated_tests_harness_payable() {
    generated_tests_case("harness_payable", &[("payable_harness", 1)]);
}

/// `sys { block_number }`, `sys { chainid }` (and their spellings) roll the
/// block and set the chain id; `sys { origin }` with other pins.
#[test]
fn generated_tests_system_context() {
    generated_tests_case("system_context", &[("system_context", 6)]);
}

/// An extern interface route that returns a record declares the struct
/// (it printed `uint256`, so the caller did not compile).
#[test]
fn generated_tests_extern_records() {
    generated_tests_case("extern_records", &[("extern_records", 2)]);
}

/// A property's `with { .. }` reads its parameters in `test` and `fuzz`
/// instances (a `test` instance reported them as unknown).
#[test]
fn generated_tests_property_pins() {
    generated_tests_case("property_pins", &[("property_pins", 3)]);
}
