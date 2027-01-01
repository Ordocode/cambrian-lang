// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! Lean emission gate for `std::` (STD-LEAN-1, docs/STDLIB.md §7).

#[path = "harness/abs_vectors.rs"]
mod abs_vectors;
#[path = "harness/div_pow_vectors.rs"]
mod div_pow_vectors;
#[path = "harness/muldiv_vectors.rs"]
mod muldiv_vectors;
#[path = "harness/tools.rs"]
mod tools;
use tools::has_lake as lake_available;
use std::collections::HashMap;
use std::path::Path;
use std::process::Command;

use cambrian_transpiler::ast;
use cambrian_transpiler::codegen::{LeanBackend, OutputBackend};
use cambrian_transpiler::project::Project;
use cambrian_transpiler::validate::{check_lean_target_compat, validate, Severity};

const STD_LEAN_CAM: &str = include_str!("fixtures/std_lean.cam");

fn parse(src: &str) -> ast::Program {
    let mut p = cambrian_transpiler::ProgramParser::new()
        .parse(src)
        .expect("fixture must parse");
    ast::normalize_program_types(&mut p);
    p
}

fn blocking_codes(prog: &ast::Program) -> Vec<&'static str> {
    let mut codes: Vec<&'static str> = validate(prog)
        .into_iter()
        .filter(|d| d.severity == Severity::Error)
        .map(|d| d.code)
        .collect();
    codes.extend(
        check_lean_target_compat(prog)
            .into_iter()
            .filter(|d| d.severity == Severity::Error)
            .map(|d| d.code),
    );
    codes
}

fn lean_project_files(source: &str) -> HashMap<String, String> {
    lean_project_files_with(source, "gen", "")
}

/// `tag` names the scratch directory; `yaml` is appended to the project file.
fn lean_project_files_with(source: &str, tag: &str, yaml: &str) -> HashMap<String, String> {
    let dir = std::env::temp_dir().join(format!("cambrian-std-lean-{tag}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("std_lean.cam"), source).unwrap();
    std::fs::write(
        dir.join("project.yaml"),
        format!("target: lean\nsources:\n  - std_lean.cam\n{yaml}"),
    )
    .unwrap();
    let project = Project::load(&dir.join("project.yaml")).expect("project loads");
    let files = LeanBackend::default().gen_project(&project);
    let _ = std::fs::remove_dir_all(&dir);
    files.into_iter().collect()
}

fn write_project_to(out_dir: &Path, files: &HashMap<String, String>) {
    for (rel, content) in files {
        let path = out_dir.join(rel);
        if let Some(parent) = path.parent() {
            std::fs::create_dir_all(parent).unwrap();
        }
        std::fs::write(path, content).unwrap();
    }
}

#[test]
fn std_lean_codegen_contains_prelude_calls() {
    let prog = parse(STD_LEAN_CAM);
    assert!(
        blocking_codes(&prog).is_empty(),
        "validator blocked std fixture: {:?}",
        blocking_codes(&prog)
    );

    let files = lean_project_files(STD_LEAN_CAM);
    let routes = files
        .get("Cambrian/Generated/StdLeanRoutes.lean")
        .expect("StdLeanRoutes.lean");
    let all_lean = files.values().map(|s| s.as_str()).collect::<Vec<_>>().join("\n");

    assert!(
        routes.contains("Cambrian.format") || routes.contains("Cambrian.formatNat"),
        "missing format lowering:\n{}",
        routes
    );
    assert!(
        all_lean.contains("Cambrian.pow") || all_lean.contains("Cambrian.powNat"),
        "missing pow lowering:\n{}",
        all_lean
    );
    assert!(routes.contains("Cambrian.parseRadixNat?"), "missing parseRadixNat? lowering:\n{}", routes);
    assert!(
        routes.contains("parseRadixSignedNat?"),
        "missing parseRadixSignedNat? lowering:\n{}",
        routes
    );
    assert!(
        routes.contains("8") && routes.contains("parseRadixNat?"),
        "expected u8 bit-width in parse lowering:\n{}",
        routes
    );
    // Radix is `Nat` on parseRadix*; BitVec ascription on the radix literal
    // (from ambient return-width expectation) must not leak into the call.
    assert!(
        !routes.contains("parseRadixNat? s_p (10 : BitVec")
            && !routes.contains("parseRadixSignedNat? s_p (10 : BitVec"),
        "radix must be Nat, not BitVec-ascribed:\n{}",
        routes
    );
    // Outer `match parse… { some/none }` must not ascribe the Option
    // scrutinee with the route return width (`: BitVec 64`).
    assert!(
        !routes.contains(") : BitVec 64) with | (Option.some")
            && !routes.contains(") : BitVec 8) with | (Option.some"),
        "Option match scrutinee must not inherit result BitVec width:\n{}",
        routes
    );
    assert!(routes.contains("Cambrian.clamp"), "missing clamp lowering:\n{}", routes);
    assert!(
        routes.contains("Cambrian.checkedMuldiv") || routes.contains("Cambrian.muldiv"),
        "missing muldiv lowering:\n{}",
        routes
    );
    assert!(all_lean.contains("Cambrian.modpow2"), "missing modpow2 lowering");
    assert!(
        !all_lean.contains("Cambrian.Unsupported"),
        "std fixture must not emit Unsupported"
    );
}

#[test]
fn std_lean_l13_rejects_crypto() {
    let src = r#"
entity E {
    routes {
        constructor() => []
        hash() -> u64 => [ return(std::crypto::sha256("x")) ]
    }
    m_x: u64 { in constructor() => 0 }
}
"#;
    let prog = parse(src);
    let codes = check_lean_target_compat(&prog);
    assert!(
        codes.iter().any(|d| d.code == "L13"),
        "expected L13 for std::crypto on Lean, got {:?}",
        codes
    );
}

#[test]
fn std_lean_lake_build_gate() {
    if std::env::var("CAMBRIAN_TEST_LEAN_BUILD").as_deref() != Ok("1") {
        eprintln!("skipping std_lean_lake_build_gate (set CAMBRIAN_TEST_LEAN_BUILD=1)");
        return;
    }
    if !lake_available() {
        panic!("CAMBRIAN_TEST_LEAN_BUILD=1 set but `lake` not on PATH");
    }

    let files = lean_project_files(STD_LEAN_CAM);
    let out_dir = std::env::temp_dir().join(format!(
        "cambrian-std-lean-lake-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&out_dir);
    std::fs::create_dir_all(&out_dir).unwrap();
    write_project_to(&out_dir, &files);

    let lake_out = Command::new("lake")
        .arg("build")
        .current_dir(&out_dir)
        .output()
        .expect("invoke lake");
    let _ = std::fs::remove_dir_all(&out_dir);
    assert!(
        lake_out.status.success(),
        "lake build failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&lake_out.stdout),
        String::from_utf8_lossy(&lake_out.stderr),
    );
}

const NUMERICS: [&str; 3] = ["overflow-wrap", "overflow-panic", "nat"];

fn numerics_files(cam: &str, numerics: &str, tag: &str) -> HashMap<String, String> {
    lean_project_files_with(cam, &format!("{tag}-{numerics}"), &format!("lean:\n  numerics: {numerics}\n"))
}

/// The helper decides what a quotient outside the word does, so each numerics
/// mode has its own; neither multiplies in the word.
#[test]
fn std_lean_muldiv_lowering_per_numerics() {
    for (numerics, div, divmod) in [
        ("overflow-wrap", "Cambrian.checkedMuldiv x y z", "Cambrian.checkedMuldivmod x y z"),
        ("overflow-panic", "Cambrian.checkedMuldivO x y z", "Cambrian.checkedMuldivmodO x y z"),
        ("nat", "Cambrian.muldivNat x y z", "(let __p := x * y; (__p / z, __p % z))"),
    ] {
        let files = numerics_files(muldiv_vectors::CAM, numerics, "muldiv-lowering");
        let pure = &files["Cambrian/Generated/Pure.lean"];
        assert!(pure.contains(div), "{numerics}: no `{div}`:\n{pure}");
        assert!(pure.contains(divmod), "{numerics}: no `{divmod}`:\n{pure}");
    }
}

/// Every vector through every route that takes its width, evaluated on the
/// generated model. A quotient that does not fit wraps (`overflow-wrap`), panics
/// `0x11` (`overflow-panic`, as on EVM) or stays exact (`nat`). A zero divisor
/// panics `0x12`; `nat` has Lean's total `/` and `%`.
fn muldiv_guards(numerics: &str) -> String {
    let nat = numerics == "nat";
    let mut out = guards_header("StdMuldivWide");
    for v in muldiv_vectors::vectors() {
        let bits = v.bits;
        let lit = |h: &str| if nat { format!("0x{h}") } else { format!("0x{h}#{bits}") };
        let args = format!("w i c {} {} {}", lit(v.x), lit(v.y), lit(v.z));
        let mut routes = vec![(format!("div{bits}"), false), (format!("divmod{bits}"), true)];
        if bits == 256 {
            routes.extend([("pureDiv256", false), ("usizeDiv256", false), ("store", false), ("pureDivmod256", true)]
                .map(|(r, pair)| (r.to_string(), pair)));
        }
        for (route, pair) in routes {
            let call = format!("StdMuldivWide.Routes.{route} {args}");
            let result = |p: &str| {
                if route == "store" { format!("({p}.storage.stdMuldivWide i).m_quotient") } else { format!("{p}.2") }
            };
            let value = |q: String, r: String| if pair { format!("({q}, {r})") } else { q };
            let guard = if nat {
                let expected = match v.exact {
                    Some((q, r)) => value(lit(q), lit(r)),
                    None => value("0".into(), format!("{} * {}", lit(v.x), lit(v.y))),
                };
                format!("{} = {expected}", result(&format!("({call})")))
            } else {
                match if numerics == "overflow-panic" { v.exact.filter(|_| v.fits()) } else { v.wrapped() } {
                    Some((q, r)) => {
                        format!("RouteResult.okAnd ({call}) (fun p => {} = {})", result("p"), value(lit(q), lit(r)))
                    }
                    None => {
                        let code = if v.exact.is_none() { "0x12" } else { "0x11" };
                        format!("panics ({call}) {code}")
                    }
                }
            };
            out.push_str(&format!("#guard decide ({guard})\n"));
        }
    }
    out
}

fn guards_header(entity: &str) -> String {
    format!(
        "import Cambrian\nopen Cambrian\n\
         private def w : Cambrian.Generated.World := Cambrian.Generated.World.default\n\
         private def i : {entity}.Identity := {entity}.Identity.mk\n\
         private def c : MsgCtx := MsgCtx.default\n\
         private def panics {{α : Type}} (r : RouteResult α) (code : Nat) : Bool :=\n  \
         match r with | .error e => e = .panic code | .ok _ => false\n"
    )
}

#[test]
fn std_lean_muldiv_exact_vectors() {
    run_guards("muldiv", muldiv_vectors::CAM, muldiv_guards);
}

/// A power outside the word fails under `overflow-panic` only, and the failure
/// reaches every `pure fn`, transform and route that contains it. `divc` and
/// `divr` add in `Nat`. Literals that fit stay total.
#[test]
fn std_lean_div_pow_lowering_per_numerics() {
    for (numerics, pow, result, literal) in [
        ("overflow-wrap", "Cambrian.pow x", "Cambrian.U256", "Cambrian.pow (10"),
        ("overflow-panic", "Cambrian.checkedPowO x", "Cambrian.RouteResult (Cambrian.U256)", "Cambrian.pow (10"),
        ("nat", "Cambrian.powNat x", "Nat", "Cambrian.powNat 10 77"),
    ] {
        let files = numerics_files(div_pow_vectors::CAM, numerics, "div-pow-lowering");
        let pure = &files["Cambrian/Generated/Pure.lean"];
        let entity = &files["Cambrian/Generated/StdDivPowWide.lean"];
        let routes = &files["Cambrian/Generated/StdDivPowWideRoutes.lean"];
        let header = |file: &str, name: &str| {
            let line = file.lines().find(|l| l.starts_with(&format!("def {name} "))).unwrap_or_else(|| panic!("no `{name}`"));
            line.to_string()
        };
        for f in ["purePow", "callsPow"] {
            assert!(header(pure, f).ends_with(&format!(" : {result} :=")), "{numerics}: {f}:\n{pure}");
        }
        assert!(pure.contains(pow) && entity.contains(pow) && routes.contains(pow), "{numerics}: no `{pow}`");
        assert!(!header(pure, "literalPow").contains("RouteResult"), "{numerics}: literalPow fails:\n{pure}");
        assert!(pure.contains(literal), "{numerics}: no `{literal}`:\n{pure}");
        for (file, name) in [(entity, "storePow8"), (entity, "storePow256"), (routes, "storePow8"), (routes, "storePow256")] {
            assert_eq!(
                header(file, name).contains("Cambrian.RouteResult"),
                numerics == "overflow-panic",
                "{numerics}: {name}:\n{file}"
            );
        }
    }
}

/// Every vector through every route that takes its operands, evaluated on the
/// generated model: `divc` / `divr` are exact in every mode; a power that does
/// not fit wraps (`overflow-wrap`), panics `0x11` (`overflow-panic`, as on EVM)
/// or stays exact (`nat`). A zero divisor panics `0x12`; `nat` divides to 0.
fn div_pow_guards(numerics: &str) -> String {
    use div_pow_vectors::Exact;
    let nat = numerics == "nat";
    let panics = numerics == "overflow-panic";
    let mut out = guards_header("StdDivPowWide");
    let lit = |h: &str, bits: usize| if nat { format!("0x{h}") } else { format!("0x{h}#{bits}") };
    for v in div_pow_vectors::vectors() {
        if !panics && !v.small_exponent() {
            continue;
        }
        for (route, member) in v.routes() {
            let call = format!("StdDivPowWide.Routes.{route} w i c {} {}", lit(v.x, v.bits), lit(v.y, v.y_bits()));
            let result = |p: &str| match member {
                Some(m) => format!("({p}.storage.stdDivPowWide i).{m}"),
                None => format!("{p}.2"),
            };
            // Only what can fail in this mode returns `RouteResult`.
            let fallible = !nat && (panics || v.function != "pow");
            let value = if nat {
                match v.exact {
                    Exact::Value(r) => Some(r),
                    Exact::ZeroDivisor => Some("0"),
                    Exact::Huge => unreachable!("a small exponent"),
                }
            } else if panics {
                v.fitting()
            } else {
                v.wrapped()
            };
            let guard = match value {
                Some(r) if fallible => {
                    format!("RouteResult.okAnd ({call}) (fun p => {} = {})", result("p"), lit(r, v.bits))
                }
                Some(r) => format!("{} = {}", result(&format!("({call})")), lit(r, v.bits)),
                None => format!("panics ({call}) {}", v.panic().expect("a failing vector")),
            };
            out.push_str(&format!("#guard decide ({guard})\n"));
        }
    }
    let ten77 = lit("dd15fe86affad91249ef0eb713f39ebeaa987b6e6fd2a0000000000000000000", 256);
    out.push_str(&format!("#guard Cambrian.Generated.Pure.literalPow = {ten77}\n"));
    out.push_str(&format!("#guard StdDivPowWide.State.default.m_scale = {}\n", lit("de0b6b3a7640000", 256)));
    out
}

#[test]
fn std_lean_div_pow_exact_vectors() {
    run_guards("div-pow", div_pow_vectors::CAM, div_pow_guards);
}

/// Only a 256-bit signed `abs` whose operand may be the smallest value fails,
/// and only under `overflow-panic`.
#[test]
fn std_lean_abs_lowering_per_numerics() {
    for (numerics, abs) in [
        ("overflow-wrap", "(Cambrian.abs x)"),
        ("overflow-panic", "(← Cambrian.checkedAbsO x)"),
        ("nat", "(Cambrian.absInt x)"),
    ] {
        let files = numerics_files(abs_vectors::CAM, numerics, "abs-lowering");
        let pure = &files["Cambrian/Generated/Pure.lean"];
        let entity = &files["Cambrian/Generated/StdAbsWide.lean"];
        let routes = &files["Cambrian/Generated/StdAbsWideRoutes.lean"];
        assert!(pure.contains(abs) && entity.contains(abs) && routes.contains(abs), "{numerics}: no `{abs}`");
        let fails = |file: &str, name: &str| {
            file.lines().find(|l| l.starts_with(&format!("def {name} "))).unwrap_or_else(|| panic!("no `{name}`")).contains("RouteResult")
        };
        for (file, name) in [(pure, "pureAbs"), (pure, "callsAbs"), (entity, "storeAbs8"), (entity, "storeAbs256"), (routes, "storeAbs256")] {
            assert_eq!(fails(file, name), numerics == "overflow-panic", "{numerics}: {name}:\n{file}");
        }
        for name in ["literalAbs", "widenedAbs", "unsignedAbs"] {
            assert!(!fails(pure, name), "{numerics}: {name}:\n{pure}");
        }
    }
}

/// Every vector through every route that takes its operand: `|x|`, except that
/// the smallest value wraps to itself (`overflow-wrap`) or panics `0x11`
/// (`overflow-panic`, as on EVM); `nat` stays exact.
fn abs_guards(numerics: &str) -> String {
    let nat = numerics == "nat";
    let panics = numerics == "overflow-panic";
    let mut out = guards_header("StdAbsWide");
    for v in abs_vectors::vectors() {
        let bits = v.bits;
        let (x, want) = if nat {
            let x = if v.is_negative() { format!("(-0x{})", v.abs) } else { format!("0x{}", v.x) };
            (x, format!("0x{}", v.abs))
        } else {
            (format!("0x{}#{bits}", v.x), format!("0x{}#{bits}", v.abs))
        };
        for (route, member) in v.routes() {
            let call = format!("StdAbsWide.Routes.{route} w i c {x}");
            let result = |p: &str| match member {
                Some(m) => format!("({p}.storage.stdAbsWide i).{m}"),
                None => format!("{p}.2"),
            };
            let guard = if !panics {
                format!("{} = {want}", result(&format!("({call})")))
            } else if v.smallest() {
                format!("panics ({call}) 0x11")
            } else {
                format!("RouteResult.okAnd ({call}) (fun p => {} = {want})", result("p"))
            };
            out.push_str(&format!("#guard decide ({guard})\n"));
        }
    }
    let (small, max) = if nat { ("(-128)", "7") } else { ("0x80#8", "(BitVec.allOnes 256)") };
    out.push_str(&format!(
        "#guard Cambrian.Generated.Pure.literalAbs = 5\n\
         #guard Cambrian.Generated.Pure.widenedAbs {small} = 128\n\
         #guard Cambrian.Generated.Pure.unsignedAbs {max} = {max}\n\
         #guard StdAbsWide.State.default.m_fixed = 7\n\
         #guard Cambrian.Generated.Pure.bareNegative = 5\n\
         #guard Cambrian.Generated.Pure.barePositive = 6\n\
         #guard Cambrian.Generated.Pure.bareUnsigned = 7\n\
         #guard StdAbsWide.State.default.m_bare = 10\n"
    ));
    // The sum and the narrowed member are checked, so they fail in one mode.
    let bare = [
        ("Cambrian.Generated.Pure.bareSign", "p = -1"),
        ("StdAbsWide.Routes.storeBare w i c", "(p.storage.stdAbsWide i).m_word = 8 ∧ (p.storage.stdAbsWide i).m_byte = 9"),
    ];
    for (call, holds) in bare {
        out.push_str(&if panics {
            format!("#guard decide (RouteResult.okAnd ({call}) (fun p => {holds}))\n")
        } else {
            format!("#guard decide (let p := {call}; {holds})\n")
        });
    }
    out
}

#[test]
fn std_lean_abs_exact_vectors() {
    run_guards("abs", abs_vectors::CAM, abs_guards);
}

/// Builds the model of `cam` under each numerics mode and checks its guards.
fn run_guards(tag: &str, cam: &str, guards: fn(&str) -> String) {
    if std::env::var("CAMBRIAN_TEST_LEAN_BUILD").as_deref() != Ok("1") {
        eprintln!("skipping the {tag} vectors (set CAMBRIAN_TEST_LEAN_BUILD=1)");
        return;
    }
    assert!(lake_available(), "CAMBRIAN_TEST_LEAN_BUILD=1 set but `lake` not on PATH");
    for numerics in NUMERICS {
        let out_dir = std::env::temp_dir().join(format!("cambrian-std-lean-{tag}-{numerics}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&out_dir);
        write_project_to(&out_dir, &numerics_files(cam, numerics, &format!("{tag}-vectors")));
        std::fs::write(out_dir.join("Vectors.lean"), guards(numerics)).unwrap();
        let mut log = String::new();
        let ok = [&["build"][..], &["env", "lean", "Vectors.lean"]].iter().all(|args| {
            let out = Command::new("lake").args(*args).current_dir(&out_dir).output().expect("invoke lake");
            log = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
            out.status.success()
        });
        let _ = std::fs::remove_dir_all(&out_dir);
        assert!(ok, "{numerics}:\n{log}");
    }
}
