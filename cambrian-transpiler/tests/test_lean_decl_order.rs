// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! Lean declaration order and tuple projections.
//!
//! Both regressions come from the same run: a Uniswap V2 pair that imported
//! `stdlib/math.cam`, transpiled clean to EVM, passed 78 Foundry tests, and
//! could not be built by Lean at all. Twelve of the thirteen errors were
//! calls to functions defined further down the file; the last was a `.0` on
//! a tuple. The EVM target is indifferent to both, so nothing upstream of
//! `lake build` noticed.

#[path = "harness/tools.rs"]
mod tools;

use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

static TEMP_COUNTER: AtomicU64 = AtomicU64::new(0);

fn tempdir(stem: &str) -> PathBuf {
    let n = TEMP_COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "cambrian-lean-decl-order-{}-{}-{}",
        stem,
        std::process::id(),
        n
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

/// Transpile `source` in single-file mode; returns the output folder.
fn transpile_lean_dir(stem: &str, source: &str) -> PathBuf {
    let dir = tempdir(stem);
    let cam = dir.join("input.cam");
    std::fs::write(&cam, source).expect("write cam");
    let out = dir.join("out");
    let result = Command::new(PathBuf::from(env!("CARGO_BIN_EXE_cambrian-transpiler")))
        .arg(&cam)
        .arg("-o")
        .arg(&out)
        .arg("--target")
        .arg("lean")
        .output()
        .expect("invoke transpiler");
    assert!(
        result.status.success(),
        "transpile failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&result.stdout),
        String::from_utf8_lossy(&result.stderr),
    );
    out
}

fn transpile_lean(stem: &str, source: &str) -> String {
    let mut text = String::new();
    let mut stack = vec![transpile_lean_dir(stem, source)];
    while let Some(d) = stack.pop() {
        let Ok(rd) = std::fs::read_dir(&d) else {
            continue;
        };
        for entry in rd.flatten() {
            let p = entry.path();
            if p.is_dir() {
                stack.push(p);
            } else if p.extension().and_then(|e| e.to_str()) == Some("lean")
                && p.file_name().and_then(|f| f.to_str()) == Some("Pure.lean")
            {
                text = std::fs::read_to_string(&p).expect("read Pure.lean");
            }
        }
    }
    assert!(!text.is_empty(), "no Pure.lean emitted");
    text
}

fn line_of(text: &str, needle: &str) -> usize {
    text.lines()
        .position(|line| line.contains(needle))
        .unwrap_or_else(|| panic!("{needle:?} not found in:\n{text}"))
}

/// A caller declared before its callee must still be emitted after it.
#[test]
fn pure_fns_are_emitted_callee_first() {
    let source = "\
pure fn caller(a: u64) -> u64 { callee(a) + 1 }
pure fn callee(a: u64) -> u64 { a * 2 }

entity Probe {
    routes { constructor() => [] }
    m_count: u64 { in constructor() => 0 }
}
";
    let text = transpile_lean("callee-first", source);

    let callee_def = line_of(&text, "def callee");
    let caller_def = line_of(&text, "def caller");
    assert!(
        callee_def < caller_def,
        "callee must precede its caller — Lean has no forward references:\n{text}"
    );
}

/// A chain of forward references orders transitively, not just pairwise.
#[test]
fn pure_fn_order_is_transitive() {
    let source = "\
pure fn top(a: u64) -> u64 { middle(a) }
pure fn middle(a: u64) -> u64 { bottom(a) + 1 }
pure fn bottom(a: u64) -> u64 { a * 2 }

entity Probe {
    routes { constructor() => [] }
    m_count: u64 { in constructor() => 0 }
}
";
    let text = transpile_lean("transitive", source);

    let bottom = line_of(&text, "def bottom");
    let middle = line_of(&text, "def middle");
    let top = line_of(&text, "def top");
    assert!(
        bottom < middle && middle < top,
        "expected bottom < middle < top:\n{text}"
    );
}

/// Cambrian indexes tuples from zero, Lean from one.
#[test]
fn tuple_projection_is_rebased_for_lean() {
    let source = "\
pure fn pair_head(a: u64, b: u64) -> u64 { split(a, b).0 }
pure fn pair_tail(a: u64, b: u64) -> u64 { split(a, b).1 }
pure fn split(a: u64, b: u64) -> (u64, u64) { (a, b) }

entity Probe {
    routes { constructor() => [] }
    m_count: u64 { in constructor() => 0 }
}
";
    let text = transpile_lean("tuple-projection", source);

    let head = text
        .lines()
        .find(|line| line.contains("Cambrian.Generated.Pure.split") && line.contains(").1"))
        .unwrap_or_else(|| panic!("no `.1` projection emitted:\n{text}"));
    assert!(!head.contains(").0"), "`.0` is not valid Lean: {head}");
    assert!(
        text.contains(").2"),
        "second component must lower to `.2`:\n{text}"
    );
}

/// A type that names a sibling through an alias follows that sibling: the
/// Lean lowering inlines aliases, so the reference is a direct one there.
#[test]
fn types_follow_siblings_named_through_an_alias() {
    let decls = "\
type Alias = Chained
type Chained = Row
type Rows = Vec<Alias>
type Mode = Kind
record Wrap { r: Alias }
record Many { rs: Rows, w: Wrap }
enum Choice { One(Alias), Other(Mode), Neither }
record Row { a: u8, k: Mode }
enum Kind { A, B }
";
    let order = [
        ("structure Row where", "structure Wrap where"),
        ("structure Row where", "structure Many where"),
        ("structure Wrap where", "structure Many where"),
        ("structure Row where", "inductive Choice where"),
        ("inductive Kind where", "structure Row where"),
        ("inductive Kind where", "inductive Choice where"),
    ];
    let rest = "routes { constructor() => [] }\n m_n: u64 { in constructor() => 0 }";
    for (scope, module, source) in [
        ("program", "Pure", format!("{decls}\nentity Host {{\n{rest}\n}}\n")),
        ("entity", "Host", format!("entity Host {{\n{decls}\n{rest}\n}}\n")),
    ] {
        let out = transpile_lean_dir(&format!("alias-order-{scope}"), &source);
        let text = std::fs::read_to_string(out.join(format!("Cambrian/Generated/{module}.lean"))).expect("read module");
        for (first, second) in order {
            assert!(
                line_of(&text, first) < line_of(&text, second),
                "{scope} scope: {first:?} must precede {second:?}:\n{text}"
            );
        }
        lake_build_if_enabled(&out);
    }
}

/// The event/error carriers fixture declares `type Decision = Outcome` and
/// uses it in a record; records are listed before enums.
#[test]
fn event_error_carriers_build_on_lean() {
    let source = include_str!("fixtures/event-error-abi-carriers.cam");
    let out = transpile_lean_dir("event-error-carriers", source);
    let pure_text = std::fs::read_to_string(out.join("Cambrian/Generated/Pure.lean")).expect("read Pure.lean");
    assert!(
        line_of(&pure_text, "inductive Outcome where") < line_of(&pure_text, "structure Report where"),
        "{pure_text}"
    );
    lake_build_if_enabled(&out);
}

fn lake_build_if_enabled(out: &std::path::Path) {
    if !tools::env_flag("CAMBRIAN_TEST_LEAN_BUILD") || !tools::has_lake() {
        eprintln!("skipping the lake leg: set CAMBRIAN_TEST_LEAN_BUILD=1 with lake on PATH");
        return;
    }
    let build = Command::new("lake").arg("build").current_dir(out).output().expect("run lake");
    assert!(
        build.status.success(),
        "lake build failed:\n{}{}",
        String::from_utf8_lossy(&build.stdout),
        String::from_utf8_lossy(&build.stderr)
    );
}

fn transpile_spec(stem: &str, source: &str) -> String {
    let dir = tempdir(stem);
    let cam = dir.join("input.cam");
    std::fs::write(&cam, source).expect("write cam");
    let out = dir.join("out");
    let result = Command::new(PathBuf::from(env!("CARGO_BIN_EXE_cambrian-transpiler")))
        .arg(&cam)
        .arg("-o")
        .arg(&out)
        .arg("--target")
        .arg("lean")
        .output()
        .expect("invoke transpiler");
    assert!(
        result.status.success(),
        "transpile failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&result.stdout),
        String::from_utf8_lossy(&result.stderr),
    );

    let mut text = String::new();
    let mut stack = vec![out];
    while let Some(d) = stack.pop() {
        let Ok(rd) = std::fs::read_dir(&d) else { continue };
        for entry in rd.flatten() {
            let p = entry.path();
            if p.is_dir() {
                stack.push(p);
            } else if p.file_name().and_then(|f| f.to_str()).is_some_and(|f| f.ends_with("Spec.lean")) {
                text = std::fs::read_to_string(&p).expect("read Spec.lean");
            }
        }
    }
    assert!(!text.is_empty(), "no *Spec.lean emitted");
    text
}

/// Deploy bindings lower to `Entity.address inst` in `expect return` (LG-013).
#[test]
fn test_expect_return_deploy_binding_lowers_to_address() {
    let source = "\
entity Probe {
    routes {
        constructor() => []
        view token0() -> address => [ return(m_token0) ]
    }
    m_token0: address { in constructor() => 0x0000000000000000000000000000000000000000 as address }
}

test \"wires token\" for Probe {
    deploy t0 = Probe() with { m_token0: 0x0000000000000000000000000000000000000001 as address }
    call token0()
    expect return t0
}
";
    let text = transpile_spec("test-deploy-binding", source);
    assert!(
        text.contains("__e0 := _result_0 = (Probe.address t0_inst)"),
        "expect return deploy binding must lower to CREATE2 address:\n{text}"
    );
    assert!(
        !text.contains("`expect return` dropped"),
        "declared deploy binding must not be dropped:\n{text}"
    );
}

/// Cross-contract `deploy` + `call peer.route` + `expect return` is lowered
/// when `InstallPeer` is supported (peer gets its own `_result` slot).
#[test]
fn return_expectation_is_dropped_with_its_cross_contract_call() {
    let source = "\
entity Probe {
    routes {
        constructor() => []
        view own_value() -> u64 => [ return(m_count) ]
        view peer_value() -> u64 => [ return(m_count) ]
    }
    m_count: u64 { in constructor() => 1 }
}

property \"P1 StaleResult\" for Probe {
    call own_value()
    expect return 1

    deploy peer = Probe() with { m_count: 7 }
    call peer.peer_value()
    expect return 7
}
";
    let text = transpile_spec("stale-result", source);

    assert!(
        text.contains("_result_0 = 1"),
        "self-call expectation must survive:\n{text}"
    );
    assert!(
        text.contains("_result_1 = 7"),
        "peer-call expectation must bind its own result slot:\n{text}"
    );
}

/// An alias of an entity-local record or enum follows the declaration; an
/// alias that names no local type keeps its place before the types.
#[test]
fn local_type_alias_follows_the_type_it_names() {
    let source = r#"
entity Host {
    record Row { a: u8 }
    enum Kind { A, B }
    type Plain = u64
    type Alias = Row
    type Chained = Alias
    type Rows = Vec<Chained>
    type Mode = Kind
    routes {
        constructor() => []
        view rows(x: Rows) -> Rows => [ return(x) ]
        view mode(x: Mode) -> Plain => [ return(3) ]
    }
    m_n: u64 { in constructor() => 0 }
}
"#;
    let out = transpile_lean_dir("local-alias", source);
    let host = std::fs::read_to_string(out.join("Cambrian/Generated/Host.lean")).expect("read Host.lean");
    let (row, kind) = (line_of(&host, "structure Row where"), line_of(&host, "inductive Kind where"));
    assert!(line_of(&host, "abbrev Plain : Type := Nat") < row, "{host}");
    for alias in ["Alias : Type := Host.Row", "Chained : Type := Host.Row", "Rows : Type := List (Host.Row)"] {
        assert!(line_of(&host, &format!("abbrev {alias}")) > row, "{alias}:\n{host}");
    }
    assert!(line_of(&host, "abbrev Mode : Type := Host.Kind") > kind, "{host}");
    lake_build_if_enabled(&out);
}

/// The record-field companions fixture declares `type Input = Row` in `Scoped`.
#[test]
fn record_field_companions_build_on_lean() {
    let source = include_str!("fixtures/solidity-record-field-hygiene/companions.cam");
    let out = transpile_lean_dir("record-field-companions", source);
    let scoped = std::fs::read_to_string(out.join("Cambrian/Generated/Scoped.lean")).expect("read Scoped.lean");
    assert!(
        line_of(&scoped, "abbrev Input : Type := Scoped.Row") > line_of(&scoped, "structure Row where"),
        "{scoped}"
    );
    lake_build_if_enabled(&out);
}
