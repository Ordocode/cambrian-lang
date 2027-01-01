// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! Which version of a member a read sees on EVM: `m` is the value before the
//! phase, `^m` the one after, wherever the generated Solidity evaluates it.
//! The expected values are the ones the Lean model gives.

use std::path::{Path, PathBuf};
use std::process::Command;

fn work_dir(stem: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("cambrian-entry-reads-{stem}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn transpile(dir: &Path, src: &str, target: &str) -> (bool, String) {
    std::fs::write(dir.join("Input.cam"), src).unwrap();
    let yaml = dir.join(format!("{target}.yaml"));
    std::fs::write(
        &yaml,
        format!("name: reads\ntarget: {target}\ndeterministic_addresses: true\noutput_dir: {target}/\nsources:\n  - Input.cam\n"),
    )
    .unwrap();
    let o = Command::new(env!("CARGO_BIN_EXE_cambrian-transpiler")).arg("--project").arg(&yaml).output().unwrap();
    let log = format!("{}{}", String::from_utf8_lossy(&o.stdout), String::from_utf8_lossy(&o.stderr));
    (o.status.success(), log)
}

/// An entity `name` whose route `go` takes `v`, with a map to read back.
fn entity(name: &str, route: &str, members: &str) -> String {
    format!(
        r#"
entity {name} {{
    routes {{
        #[factory_only] constructor() => []
        {route}
        view saved(k: U256) -> U256 => [ return(m_out[k]) ]
    }}
{members}
}}
"#
    )
}

fn test(entity: &str, calls: &str, key: u64, expected: u64) -> String {
    format!("test \"{entity} saved {key}\" for {entity} {{\n  call constructor()\n{calls}  call saved({key})\n  expect return {expected}\n}}\n")
}

const PLAIN: &str = "go(v: U256) => []";
const DATA: &str = "    m_data: HashMap<U256, U256> { in go(v) => m_data.update(v, m_data[v] + v) }\n";

/// A transform that runs after the first writes of the phase and also needs
/// an entry value those writes replaced is refused, whichever operand reads
/// it. Before, only a read in the same expression as `^m` was.
#[test]
fn a_deferred_transform_with_a_replaced_entry_read_is_refused() {
    let at = "pure fn at(m: HashMap<U256, U256>, k: U256) -> U256 { m[k] }\nrecord Pair { a: U256, b: U256 }\n";
    let out = |t: &str| format!("{DATA}    m_n: U256 {{ in go(v) => v }}\n    m_out: HashMap<U256, U256> {{ in go(v) => {t} }}\n");
    let other = "    m_flat: HashMap<U256, U256> { in go(v) => m_flat.update(v, 1) }\n";
    let mut cases = vec![
        out("m_out.insert(m_data[v], ^m_data[v])"),
        out("m_out.insert(m_n, ^m_data[v])"),
        out("m_out.insert(v, ^m_data[v] + m_n)"),
        out("{ let old = m_n; m_out.insert(v, ^m_data[v] + old) }"),
        out("{ let old = m_data[v]; m_out.insert(v, ^m_data[v] + old) }"),
        out("{ let old = at(m_data, v); m_out.insert(v, ^m_data[v] + old) }"),
        out("{ let had = m_data.exists(v); let x = if had { 0 as U256 } else { ^m_data[v] }; m_out.insert(v, x) }"),
        out("{ let n = m_data.len(); m_out.insert(v, ^m_data[v] + (n as U256)) }"),
        out("{ if m_n == 0 { m_out.insert(v, ^m_data[v]) } else { m_out } }"),
        out("{ let x = match m_n { 0 => 1 as U256, _ => 2 }; m_out.insert(v, ^m_data[v] + x) }"),
        out("m_out.insert(v, 1).insert(m_n, ^m_data[v])"),
    ];
    for (i, body) in cases.iter_mut().enumerate() {
        body.push_str(if i % 2 == 0 { "" } else { other });
    }
    // Two late maps that read each other's entry value: one has to commit
    // first.
    cases.push(format!(
        "{DATA}    m_mid: HashMap<U256, U256> {{ in go(v) => {{ let old = m_out[v]; m_mid.update(v, ^m_data[v] + old) }} }}\n    m_out: HashMap<U256, U256> {{ in go(v) => {{ let old = m_mid[v]; m_out.update(v, ^m_data[v] + old) }} }}\n"
    ));
    let dir = work_dir("refused");
    for members in &cases {
        let src = format!("{at}{}", entity("A", PLAIN, members));
        let (ok, log) = transpile(&dir, &src, "evm");
        assert!(!ok && log.contains("error [X01]") && log.contains("split the transform over two phases"), "{members}\n{log}");
        let (ok, log) = transpile(&dir, &src, "lean");
        assert!(ok, "{members}\n{log}");
    }
    let phased = entity(
        "A",
        "go(v: U256) => [ write: [] save: [] ]",
        "    m_data: HashMap<U256, U256> { in go(v) => write: m_data.insert(v, v) }\n    m_out: HashMap<U256, U256> { in go(v) => write: m_out.insert(m_data[v], ^m_data[v]) }\n",
    );
    let (ok, log) = transpile(&dir, &phased, "evm");
    assert!(!ok && log.contains("split the transform over two phases"), "{log}");
    let _ = std::fs::remove_dir_all(&dir);
}

/// Everything here compiles, and each test pins the value of the source.
#[test]
fn reads_see_the_version_they_name() {
    let mut src = String::from(
        "pure fn combine(a: HashMap<U256, U256>, b: HashMap<U256, U256>, k: U256) -> U256 { a[k] | b[k] }\nrecord Item { x: U256 }\n",
    );
    let mut add = |name: &str, route: &str, members: &str, tests: &str| {
        src.push_str(&entity(name, route, members));
        src.push_str(tests);
    };
    let go = "  call go(7)\n";

    // The old entry of the deferred map itself is still in storage.
    add(
        "Own",
        PLAIN,
        &format!("{DATA}    m_out: HashMap<U256, U256> {{ in go(v) => {{ let old = m_out[v]; m_out.update(v, old + ^m_data[v]) }} }}\n"),
        &test("Own", "  call go(7)\n  call go(7)\n", 7, 21),
    );
    // So is that of a map that commits after it.
    add(
        "Later",
        PLAIN,
        &format!("{DATA}    m_late: HashMap<U256, U256> {{ in go(v) => m_late.update(v, ^m_data[v]) }}\n    m_out: HashMap<U256, U256> {{ in go(v) => {{ let old = m_late[v]; m_out.update(v, old * 100 + ^m_data[v]) }} }}\n"),
        &test("Later", "  call go(7)\n  call go(7)\n", 7, 714),
    );
    // The two ways out the message names.
    add(
        "FromEntry",
        PLAIN,
        &format!("{DATA}    m_out: HashMap<U256, U256> {{ in go(v) => {{ let old = m_data[v]; m_out.update(v, old * 100 + (old + v)) }} }}\n"),
        &test("FromEntry", "  call go(7)\n  call go(7)\n", 7, 714),
    );
    add(
        "Phased",
        "go(v: U256) => [ write: [] sum: [] ]",
        "    m_data: HashMap<U256, U256> { in go(v) => write: m_data.update(v, m_data[v] + v) }\n    m_out: HashMap<U256, U256> { in go(v) => write: m_out.update(v, m_data[v] * 100) sum: m_out.update(v, m_out[v] + m_data[v]) }\n",
        &test("Phased", "  call go(7)\n  call go(7)\n", 7, 714),
    );

    // `^` of a Vec the phase pushes to or clears.
    let values = "    m_values: Vec<U256> { in go(v) => m_values.push(v) }\n";
    for (name, e, expected) in [("PushLen", "^m_values.len()", 1), ("PushItem", "^m_values[0]", 7), ("EntryLen", "m_values.len()", 0)] {
        add(name, PLAIN, &format!("{values}    m_out: HashMap<U256, U256> {{ in go(v) => m_out.insert(v, {e} as U256) }}\n"), &test(name, go, 7, expected));
    }
    add(
        "PushPhase",
        "go(v: U256) => [ write: [] save: [] ]",
        "    m_values: Vec<U256> { in go(v) => write: m_values.push(v) }\n    m_out: HashMap<U256, U256> { in go(v) => write: m_out.insert(v, ^m_values.len() as U256) }\n",
        &test("PushPhase", go, 7, 1),
    );
    add(
        "Cleared",
        "fill(v: U256) => []\n        go(v: U256) => []",
        "    m_items: Vec<Item> { in fill(v) => m_items.push(Item { x: v })\n        in go(v) => {} }\n    m_out: HashMap<U256, U256> { in go(v) => m_out.insert(v, 5 + (^m_items.len() as U256)) }\n",
        &test("Cleared", "  call fill(1)\n  call go(7)\n", 7, 5),
    );

    // Two storage maps in one call: the snapshot looks at both.
    for (name, args) in [("First", "m_data, m_other"), ("Second", "m_other, m_data")] {
        add(
            name,
            &format!("go(v: U256) -> U256 => [ return(combine({args}, v)) ]"),
            &format!("{DATA}    m_other: HashMap<U256, U256> {{}}\n    m_out: HashMap<U256, U256> {{}}\n"),
            &format!("test \"{name}\" for {name} {{\n  call constructor()\n  call go(7)\n  expect return 0\n  call go(7)\n  expect return 7\n}}\n"),
        );
    }

    let both = src.clone();
    let mut add = |name: &str, route: &str, members: &str, tests: &str| {
        src.push_str(&entity(name, route, members));
        src.push_str(tests);
    };

    // The keys of a nested place fail outermost first. Lean's default
    // numerics have no failing arithmetic.
    let max = "115792089237316195423570985008687907853269984665640564039457584007913129639935";
    for (name, place, both) in [
        ("DivFirst", format!("m_deep[1 / d][((x + {max}), 2).1]"), "0x12"),
        ("AddFirst", format!("m_deep[x + {max}][(1 / d, 2).1]"), "0x11"),
    ] {
        add(
            name,
            &format!("view probe(d: U256, x: U256) -> U256 => [ return({place}) ]"),
            "    m_deep: HashMap<U256, HashMap<U256, U256>> {}\n    m_out: HashMap<U256, U256> {}\n",
            &[(0, 1, format!("panic {both}")), (1, 1, "panic 0x11".into()), (0, 0, "panic 0x12".into()), (1, 0, "return 0".into())]
                .map(|(d, x, r)| format!("test \"{name} {d} {x}\" for {name} {{\n  call constructor()\n  call probe({d}, {x})\n  expect {r}\n}}\n"))
                .concat(),
        );
    }

    let dir = work_dir("values");
    for (target, src) in [("lean", &both), ("evm", &src)] {
        let (ok, log) = transpile(&dir, src, target);
        assert!(ok, "{target}\n{log}");
    }
    if Command::new("forge").arg("--version").output().is_err() {
        eprintln!("skipping: forge not found in PATH");
        return;
    }
    let out = dir.join("evm");
    cambrian_transpiler::codegen::evm_test_codegen::install_forge_std(&out).unwrap_or_else(|e| panic!("{e}"));
    let forge = Command::new("forge").args(["test", "-vv", "--root"]).arg(&out).output().unwrap();
    let log = format!("{}\n{}", String::from_utf8_lossy(&forge.stdout), String::from_utf8_lossy(&forge.stderr));
    assert!(forge.status.success() && !log.contains("[FAIL") && log.contains("[PASS]"), "{log}");
    if std::env::var_os("KEEP_ENTRY_READS").is_none() {
        let _ = std::fs::remove_dir_all(&dir);
    }
}
