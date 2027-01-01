// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! Phase L Wave 6 — EVM↔Lean differential gate for shared `std::math` (T-STD-DIFF-001).
//! T-STD-DIFF-002: `muldiv` / `muldivmod` against exact values. The Lean half of
//! the same vectors is `test_std_lean.rs::std_lean_muldiv_exact_vectors`.
//! T-STD-DIFF-003: `divc` / `divr` / `pow`, with
//! `test_std_lean.rs::std_lean_div_pow_exact_vectors`.
//! T-STD-DIFF-004: `abs`, with `test_std_lean.rs::std_lean_abs_exact_vectors`.
//!
//! See `docs/AUDIT_EVM_LEAN.md` §6 Phase L / §3.8 STD-H-DIFF-1.

#[path = "harness/abs_vectors.rs"]
mod abs_vectors;
#[path = "harness/div_pow_vectors.rs"]
mod div_pow_vectors;
#[path = "harness/muldiv_vectors.rs"]
mod muldiv_vectors;
#[path = "harness/tools.rs"]
mod tools;
use tools::has_forge;
use std::collections::HashMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use cambrian_transpiler::codegen::{EvmSolidityBackend, LeanBackend, OutputBackend};
use cambrian_transpiler::project::Project;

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

const TEST_ID: &str = "T-STD-DIFF-001";
const HYPOTHESIS: &str = "STD-H-DIFF-1";
const CAM_NAME: &str = "std_diff_math.cam";
const EVM_YAML: &str = "std_diff_math_evm.yaml";
const LEAN_YAML: &str = "std_diff_math_lean.yaml";
const FORGE_TEST_FILE: &str = "StdDiffMath.t.sol";
const FORGE_CONTRACT: &str = "StdDiffMathTest";
const LEAN_ROUTES_FILE: &str = "Cambrian/Generated/StdDiffMathRoutes.lean";
const REPRO_SUBDIR: &str = "std_diff_repro/t_std_diff_001";

static OUT_COUNTER: AtomicU64 = AtomicU64::new(0);

fn audit_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/audit")
}

fn fixtures_dir() -> PathBuf {
    audit_root().join("fixtures")
}

fn unique_out_dir(tag: &str) -> PathBuf {
    let n = OUT_COUNTER.fetch_add(1, Ordering::Relaxed);
    std::env::temp_dir().join(format!(
        "cambrian-audit-std-diff-{}-{}-{}",
        tag,
        std::process::id(),
        n
    ))
}

fn ensure_forge_std(out_dir: &Path) {
    cambrian_transpiler::codegen::evm_test_codegen::install_forge_std(out_dir)
        .unwrap_or_else(|e| panic!("{e} in {}", out_dir.display()));
}

fn extract_route_body(lean: &str, route_name: &str) -> Option<String> {
    let needle = format!("def {route_name} ");
    let start = lean.find(&needle)?;
    let rest = &lean[start..];
    let end = rest.find("\n\n").unwrap_or(rest.len());
    Some(rest[..end].to_string())
}

struct ForgeRun {
    ok: bool,
    log: String,
}

struct LeanInspect {
    ok: bool,
    detail: String,
}

fn run_forge() -> ForgeRun {
    let out_dir = unique_out_dir("forge");
    let _ = fs::remove_dir_all(&out_dir);
    fs::create_dir_all(&out_dir).expect("create out dir");

    let yaml = fixtures_dir().join(EVM_YAML);
    let project = Project::load(&yaml).expect("load evm project");
    let det = project.config.deterministic_addresses.unwrap_or(true);
    let backend = EvmSolidityBackend {
        deterministic_addresses: det,
    };
    for (rel, contents) in backend.gen_project(&project) {
        let path = out_dir.join(&rel);
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent).expect("mkdir");
        }
        fs::write(path, contents).expect("write sol");
    }

    fs::write(out_dir.join("foundry.toml"), FOUNDRY_TOML).expect("foundry.toml");

    let test_dir = out_dir.join("test");
    fs::create_dir_all(&test_dir).expect("test dir");
    let src_test = fixtures_dir().join("forge").join(FORGE_TEST_FILE);
    fs::copy(&src_test, test_dir.join(FORGE_TEST_FILE)).expect("copy forge test");
    ensure_forge_std(&out_dir);

    let forge = Command::new("forge")
        .args([
            "test",
            "--match-contract",
            FORGE_CONTRACT,
            "-vv",
            "--root",
        ])
        .arg(&out_dir)
        .output()
        .expect("forge test");

    let log = format!(
        "stdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&forge.stdout),
        String::from_utf8_lossy(&forge.stderr)
    );
    let ok = forge.status.success();
    let _ = fs::remove_dir_all(&out_dir);
    ForgeRun { ok, log }
}

fn inspect_lean_route(
    files: &HashMap<String, String>,
    route_name: &str,
    required: &[&str],
    forbidden: &[&str],
) -> LeanInspect {
    let lean = match files.get(LEAN_ROUTES_FILE) {
        Some(s) => s,
        None => {
            return LeanInspect {
                ok: false,
                detail: format!("missing {LEAN_ROUTES_FILE}"),
            };
        }
    };
    let body = match extract_route_body(lean, route_name) {
        Some(b) => b,
        None => {
            return LeanInspect {
                ok: false,
                detail: format!("route `{route_name}` not found in {LEAN_ROUTES_FILE}"),
            };
        }
    };

    for needle in forbidden {
        if body.contains(needle) {
            return LeanInspect {
                ok: false,
                detail: format!(
                    "route `{route_name}` contains forbidden `{needle}`\n{body}"
                ),
            };
        }
    }
    for needle in required {
        if !body.contains(needle) {
            return LeanInspect {
                ok: false,
                detail: format!(
                    "route `{route_name}` missing `{needle}`\n{body}"
                ),
            };
        }
    }

    LeanInspect {
        ok: true,
        detail: format!("route `{route_name}` aligned: {body}"),
    }
}

fn inspect_lean() -> LeanInspect {
    let yaml = fixtures_dir().join(LEAN_YAML);
    let project = Project::load(&yaml).expect("load lean project");
    let files: HashMap<String, String> = LeanBackend::default()
        .gen_project(&project)
        .into_iter()
        .collect();

    let muldiv = inspect_lean_route(
        &files,
        "runMuldiv",
        &["Cambrian.checkedMuldiv (100 : Cambrian.U256) (200 : Cambrian.U256) (50 : Cambrian.U256)"],
        &["Cambrian.Unsupported"],
    );
    if !muldiv.ok {
        return muldiv;
    }

    let clamp = inspect_lean_route(
        &files,
        "runClamp",
        &["Cambrian.castWidth 64 (Cambrian.clamp (150 : Cambrian.U256) (0 : Cambrian.U256) (100 : Cambrian.U256))"],
        &["Cambrian.Unsupported"],
    );
    if !clamp.ok {
        return clamp;
    }

    LeanInspect {
        ok: true,
        detail: format!("{}\n{}", muldiv.detail, clamp.detail),
    }
}

fn write_repro(forge_log: &str, lean_detail: &str, diverged: bool) {
    let dir = audit_root().join(REPRO_SUBDIR);
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create repro dir");

    let fixtures = fixtures_dir();
    let _ = fs::copy(fixtures.join(CAM_NAME), dir.join(CAM_NAME));
    let _ = fs::copy(fixtures.join(EVM_YAML), dir.join(EVM_YAML));
    let _ = fs::copy(fixtures.join(LEAN_YAML), dir.join(LEAN_YAML));
    let _ = fs::copy(
        fixtures.join("forge").join(FORGE_TEST_FILE),
        dir.join(FORGE_TEST_FILE),
    );

    fs::write(dir.join("forge.log"), forge_log).expect("forge.log");
    fs::write(dir.join("lean_inspect.txt"), lean_detail).expect("lean_inspect.txt");

    let note = format!(
        "# {TEST_ID} / {HYPOTHESIS} repro\n\n\
         Divergence: {}\n\n\
         Fixture: `tests/audit/fixtures/{CAM_NAME}`\n\n\
         Re-run:\n\
         `cargo test -p cambrian-transpiler --test test_audit_std_diff audit_std_diff_math -- --nocapture`\n\n\
         --- forge log ---\n\
         {forge_log}\n\n\
         --- lean inspect ---\n\
         {lean_detail}\n",
        if diverged {
            "YES — EVM PASS, Lean not aligned"
        } else {
            "forge or inspect failure"
        },
    );
    fs::write(dir.join("NOTE.md"), note).expect("NOTE.md");
}

#[test]
fn audit_std_diff_math() {
    if !has_forge() {
        eprintln!(
            "skipping audit_std_diff_math: forge not on PATH (coverage / \
             non-Foundry CI images; Forge execution lives in \
             test-transpiler-phase-m-gates)"
        );
        return;
    }

    let forge = run_forge();
    let lean = inspect_lean();

    let diverged = forge.ok && !lean.ok;
    let ok = forge.ok && lean.ok;

    if !ok {
        write_repro(&forge.log, &lean.detail, diverged);
    }

    let verdict = if ok {
        "PASS — STD-H-DIFF-1 REFUTED (forge + Lean aligned)"
    } else if diverged {
        "FAIL — STD-H-DIFF-1 CONFIRMED (EVM PASS, Lean diverged)"
    } else if !forge.ok {
        "FAIL — forge did not PASS"
    } else {
        "FAIL — unexpected state"
    };

    eprintln!(
        "{TEST_ID} {HYPOTHESIS}: {verdict}\n\
         EVM forge: {}\n{}\n\
         Lean inspect: {}\n{}",
        if forge.ok { "PASS" } else { "FAIL" },
        forge.log,
        if lean.ok { "PASS" } else { "FAIL" },
        lean.detail,
    );

    let repro = audit_root().join(REPRO_SUBDIR);
    assert!(
        ok,
        "{TEST_ID} {HYPOTHESIS} — repro: {}\nforge ok={} lean ok={} diverged={}",
        repro.display(),
        forge.ok,
        lean.ok,
        diverged,
    );
}

/// Every vector through every route that takes its width: the exact pair when
/// the quotient fits, panic `0x11` when it does not, `0x12` for a zero divisor.
#[test]
fn audit_std_diff_muldiv_exact_vectors() {
    if !has_forge() {
        eprintln!("skipping audit_std_diff_muldiv_exact_vectors: forge not on PATH");
        return;
    }
    let mut tests = String::new();
    for bits in [8, 64, 128, 256] {
        tests.push_str(&format!("    function test_vectors_{bits}() public {{\n"));
        for v in muldiv_vectors::vectors().iter().filter(|v| v.bits == bits) {
            let (q, r) = v.exact.filter(|_| v.fits()).unwrap_or(("0", "0"));
            let panic = match v.exact {
                None => "0x12",
                Some(_) if !v.fits() => "0x11",
                Some(_) => "0",
            };
            tests.push_str(&format!(
                "        check({bits}, {}, {}, {}, {}, {}, {panic});\n",
                word(v.x), word(v.y), word(v.z), word(q), word(r)
            ));
        }
        tests.push_str("    }\n");
    }
    let test = MULDIV_FORGE_TEST.replace("    // VECTORS\n", &tests);
    run_vectors("T-STD-DIFF-002", "muldiv", muldiv_vectors::CAM, &test, "4 passed");
}

/// `uint256(..)`: a 40-digit literal would be read as an address.
fn word(hex: &str) -> String {
    format!("uint256(0x{hex:0>64})")
}

/// Runs the Forge test `test` against the contract `cam` lowers to, which it
/// imports as `../src/_std-<tag>-wide_project.sol`.
fn run_vectors(id: &str, tag: &str, cam: &str, test: &str, passed: &str) {
    let out_dir = unique_out_dir(tag);
    let _ = fs::remove_dir_all(&out_dir);
    fs::create_dir_all(out_dir.join("test")).expect("create out dir");
    fs::write(out_dir.join("vectors.cam"), cam).expect("write cam");
    fs::write(
        out_dir.join("project.yaml"),
        format!("name: std-{tag}-wide\ntarget: evm\nsources:\n  - vectors.cam\n"),
    )
    .expect("write yaml");
    let project = Project::load(&out_dir.join("project.yaml")).expect("load project");
    let backend = EvmSolidityBackend { deterministic_addresses: true };
    for (rel, contents) in backend.gen_project(&project) {
        let path = out_dir.join(&rel);
        fs::create_dir_all(path.parent().expect("parent")).expect("mkdir");
        fs::write(path, contents).expect("write sol");
    }
    fs::write(out_dir.join("foundry.toml"), FOUNDRY_TOML).expect("foundry.toml");
    fs::write(out_dir.join("test/Vectors.t.sol"), test).expect("write test");
    ensure_forge_std(&out_dir);

    let forge = Command::new("forge")
        .args(["test", "--match-path", "test/Vectors.t.sol", "-vv", "--root"])
        .arg(&out_dir)
        .output()
        .expect("forge test");
    let log = format!(
        "{}\n{}",
        String::from_utf8_lossy(&forge.stdout),
        String::from_utf8_lossy(&forge.stderr)
    );
    let _ = fs::remove_dir_all(&out_dir);
    assert!(forge.status.success() && log.contains(passed), "{id} forge:\n{log}");
}

/// Every vector through every route that takes its operands: the exact value,
/// panic `0x11` for a power that does not fit, `0x12` for a zero divisor.
#[test]
fn audit_std_diff_div_pow_exact_vectors() {
    if !has_forge() {
        eprintln!("skipping audit_std_diff_div_pow_exact_vectors: forge not on PATH");
        return;
    }
    let vectors = div_pow_vectors::vectors();
    let mut tests = String::new();
    for function in ["divc", "divr", "pow"] {
        for bits in [8, 64, 128, 256] {
            tests.push_str(&format!("    function test_{function}_{bits}() public {{\n"));
            for v in vectors.iter().filter(|v| v.function == function && v.bits == bits) {
                let want = word(v.fitting().unwrap_or("0"));
                let code = v.panic().unwrap_or("0");
                for (route, member) in v.routes() {
                    let (check, getter) = match member {
                        None => ("read", String::new()),
                        Some(m) => ("store", format!("\"{m}()\", ")),
                    };
                    tests.push_str(&format!(
                        "        {check}(\"{route}(uint{bits},uint{})\", {getter}{}, {}, {want}, {code});\n",
                        v.y_bits(), word(v.x), word(v.y)
                    ));
                }
            }
            tests.push_str("    }\n");
        }
    }
    let test = DIV_POW_FORGE_TEST.replace("    // VECTORS\n", &tests);
    run_vectors("T-STD-DIFF-003", "div-pow", div_pow_vectors::CAM, &test, "13 passed");
}

const DIV_POW_FORGE_TEST: &str = r#"// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.24;

import "forge-std/Test.sol";
import "../src/_std-div-pow-wide_project.sol";

contract StdDivPowWideTest is Test {
    StdDivPowWide internal sut = new StdDivPowWide(address(this));

    function run(string memory sig, uint256 x, uint256 y, bytes memory want, uint256 code) internal {
        (bool ok, bytes memory data) = address(sut).call(abi.encodeWithSignature(sig, x, y));
        assertEq(ok, code == 0, sig);
        assertEq(data, code == 0 ? want : abi.encodeWithSignature("Panic(uint256)", code), sig);
    }

    function read(string memory sig, uint256 x, uint256 y, uint256 want, uint256 code) internal {
        run(sig, x, y, abi.encode(want), code);
    }

    function store(string memory sig, string memory getter, uint256 x, uint256 y, uint256 want, uint256 code) internal {
        run(sig, x, y, "", code);
        if (code != 0) return;
        (, bytes memory data) = address(sut).staticcall(abi.encodeWithSignature(getter));
        assertEq(data, abi.encode(want), sig);
    }

    function test_literals() public view {
        assertEq(sut.literalPow256(), 10 ** 77);
        assertEq(sut.m_scale(), 10 ** 18);
    }

    // VECTORS
}
"#;

const MULDIV_FORGE_TEST: &str = r#"// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.24;

import "forge-std/Test.sol";
import "../src/_std-muldiv-wide_project.sol";

contract StdMuldivWideTest is Test {
    StdMuldivWide internal sut = new StdMuldivWide(address(this));

    function check(uint256 bits, uint256 x, uint256 y, uint256 z, uint256 q, uint256 r, uint256 code) internal {
        string memory n = vm.toString(bits);
        string memory ty = string.concat("uint", n);
        route(string.concat("div", n), ty, x, y, z, abi.encode(q), code);
        route(string.concat("divmod", n), ty, x, y, z, abi.encode(q, r), code);
        if (bits != 256) return;
        route("pureDiv256", ty, x, y, z, abi.encode(q), code);
        route("pureDivmod256", ty, x, y, z, abi.encode(q, r), code);
        route("usizeDiv256", ty, x, y, z, abi.encode(q), code);
        route("store", ty, x, y, z, "", code);
        if (code == 0) assertEq(sut.m_quotient(), q, "stored quotient");
    }

    function route(string memory name, string memory ty, uint256 x, uint256 y, uint256 z, bytes memory want, uint256 code)
        internal
    {
        string memory sig = string.concat(name, "(", ty, ",", ty, ",", ty, ")");
        (bool ok, bytes memory data) = address(sut).call(abi.encodeWithSignature(sig, x, y, z));
        assertEq(ok, code == 0, name);
        assertEq(data, code == 0 ? want : abi.encodeWithSignature("Panic(uint256)", code), name);
    }

    // VECTORS
}
"#;

/// Every vector through every route that takes its operand: `|x|`, or panic
/// `0x11` for the smallest value.
#[test]
fn audit_std_diff_abs_exact_vectors() {
    if !has_forge() {
        eprintln!("skipping audit_std_diff_abs_exact_vectors: forge not on PATH");
        return;
    }
    let mut tests = String::new();
    for bits in [8, 64, 128, 256] {
        tests.push_str(&format!("    function test_abs_{bits}() public {{\n"));
        for v in abs_vectors::vectors().iter().filter(|v| v.bits == bits) {
            for (route, member) in v.routes() {
                let getter = member.map(|m| format!("{m}()")).unwrap_or_default();
                // The ABI word of a negative operand is sign-extended.
                let fill = if v.is_negative() { "f" } else { "0" };
                tests.push_str(&format!(
                    "        check(\"{route}(int{bits})\", \"{getter}\", uint256(0x{}{}), {}, {});\n",
                    fill.repeat(64 - v.x.len()), v.x, word(v.abs), v.smallest()
                ));
            }
        }
        tests.push_str("    }\n");
    }
    let test = ABS_FORGE_TEST.replace("    // VECTORS\n", &tests);
    run_vectors("T-STD-DIFF-004", "abs", abs_vectors::CAM, &test, "6 passed");
}

const ABS_FORGE_TEST: &str = r#"// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.24;

import "forge-std/Test.sol";
import "../src/_std-abs-wide_project.sol";

contract StdAbsWideTest is Test {
    StdAbsWide internal sut = new StdAbsWide(address(this));

    /// `getter` names the member a storing route writes.
    function check(string memory sig, string memory getter, uint256 x, uint256 want, bool smallest) internal {
        bool stores = bytes(getter).length != 0;
        (bool ok, bytes memory data) = address(sut).call(abi.encodeWithSignature(sig, x));
        assertEq(ok, !smallest, sig);
        if (smallest) {
            assertEq(data, abi.encodeWithSignature("Panic(uint256)", 0x11), sig);
            return;
        }
        if (stores) (, data) = address(sut).staticcall(abi.encodeWithSignature(getter));
        assertEq(data, abi.encode(want), sig);
    }

    function test_cannot_fail() public view {
        assertEq(sut.literal(), 5);
        assertEq(sut.widened(-128), 128);
        assertEq(sut.unsigned(type(uint256).max), type(uint256).max);
        assertEq(sut.m_fixed(), 7);
    }

    function test_bare_numbers() public {
        (int256 negative, int256 positive) = sut.bareSigned();
        assertEq(negative, 5);
        assertEq(positive, 6);
        (uint256 unsigned, int256 signs) = sut.bare();
        assertEq(unsigned, 7);
        assertEq(signs, -1);
        assertEq(sut.m_bare(), 10);
        sut.storeBare();
        assertEq(sut.m_word(), 8);
        assertEq(sut.m_byte(), 9);
    }

    // VECTORS
}
"#;
