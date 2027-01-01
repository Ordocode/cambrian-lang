// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! TYPED-LIT-3 — typed `let x: T =` in spec bodies + T25 validation.

use cambrian_transpiler::ast::{Program, TestStep, Type};
use cambrian_transpiler::codegen::evm_test_codegen::generate_evm_tests;
#[cfg(feature = "rust-targets")]
use cambrian_transpiler::codegen::test_codegen::generate_tests;
use cambrian_transpiler::codegen::{LeanBackend, OutputBackend};
#[cfg(feature = "rust-targets")]
use cambrian_transpiler::project::FuzzConfig;
use cambrian_transpiler::project::InvariantConfig;
use cambrian_transpiler::ProgramParser;

fn parse(src: &str) -> Program {
    let mut program = ProgramParser::new()
        .parse(src)
        .unwrap_or_else(|e| panic!("parse: {e}"));
    cambrian_transpiler::ast::normalize_program_types(&mut program);
    program
}

#[test]
fn typed_lit_parse_spec_let_with_type() {
    let program = parse(
        r#"
        entity Token {
            routes { go() => [] }
            m_n: u64 { in go() => m_n }
        }
        test "typed let" for Token {
            let deployer: address = 0x0000000000000000000000000000000000000000000000000000000000000d01
            call go()
        }
    "#,
    );
    let step = &program.tests[0].body[0];
    assert!(matches!(
        step,
        TestStep::Let {
            name,
            ty: Some(Type::Simple(s)),
            ..
        } if name == "deployer" && s == "address"
    ));
}

#[test]
fn typed_lit_t25_rejects_incompatible_spec_let() {
    let program = parse(
        r#"
        entity Token {
            routes { go() => [] }
            m_n: u64 { in go() => m_n }
        }
        test "bad typed let" for Token {
            let flag: bool = 1
            call go()
        }
    "#,
    );
    let diags = cambrian_transpiler::validate::validate(&program);
    assert!(
        diags.iter().any(|d| d.code == "T30"),
        "T30 must reject bool let from numeric literal: {diags:?}"
    );
}

#[test]
fn typed_lit_harness_emits_typed_address_let() {
    let program = parse(
        r#"
        entity Token {
            routes {
                transfer(to: address, amount: u64) => []
            }
            m_balance: u64 { in transfer(to, amount) => m_balance }
        }
        test "typed addr let" for Token {
            let to: address = 0x0000000000000000000000000000000000000000000000000000000000000d01
            call transfer(to, 1)
        }
    "#,
    );
    let files = generate_evm_tests(&program, true, &InvariantConfig::default());
    let sol = files
        .into_iter()
        .find(|(path, _)| path.ends_with(".t.sol"))
        .map(|(_, s)| s)
        .expect("test sol");
    assert!(
        sol.contains("address to = address(uint160"),
        "typed let must declare address and wrap literal: {sol}"
    );
}

#[cfg(feature = "rust-targets")]
#[test]
fn typed_lit_native_harness_typed_address_let() {
    let program = parse(
        r#"
        entity Token {
            routes { go() => [] }
            m_n: u64 { in go() => m_n }
        }
        test "native typed addr let" for Token {
            let deployer: address = 0x0000000000000000000000000000000000000000000000000000000000000d01
            call go()
        }
    "#,
    );
    let rust = generate_tests(
        &program,
        "token",
        &FuzzConfig::default(),
        &InvariantConfig::default(),
    )
    .expect("native tests");
    assert!(
        rust.contains("\"0x0000000000000000000000000000000000000d01\".to_string()"),
        "typed address let must lower to hex string on native harness: {rust}"
    );
}


#[test]
fn typed_lit_lean_spec_let_address_width() {
    let program = parse(
        r#"
        entity Token {
            routes { go() => [] }
            m_n: u64 { in go() => m_n }
        }
        test "lean typed addr let" for Token {
            let deployer: address = 0x0000000000000000000000000000000000000000000000000000000000000d01
            call go()
        }
    "#,
    );
    let backend = LeanBackend { single_file_nat: false, ..LeanBackend::default() };
    let spec = backend
        .extra_files(&program, "Token")
        .into_iter()
        .find(|(p, _)| p.ends_with("TokenSpec.lean"))
        .map(|(_, c)| c)
        .expect("TokenSpec.lean");
    assert!(
        spec.contains("let deployer := (3329 : Cambrian.Address)"),
        "typed address let must honor decl ty as BitVec 160 in Lean spec: {spec}"
    );
}

/// Every file under `dir`, by relative path.
fn read_tree(dir: &std::path::Path) -> std::collections::BTreeMap<String, String> {
    fn walk(root: &std::path::Path, dir: &std::path::Path, out: &mut std::collections::BTreeMap<String, String>) {
        for entry in std::fs::read_dir(dir).expect("read output dir") {
            let path = entry.expect("dir entry").path();
            if path.is_dir() {
                walk(root, &path, out);
            } else {
                let rel = path.strip_prefix(root).unwrap().display().to_string();
                out.insert(rel, std::fs::read_to_string(&path).expect("read output file"));
            }
        }
    }
    let mut out = std::collections::BTreeMap::new();
    walk(dir, dir, &mut out);
    out
}

/// The type of `let amount=258` was read from the property's or from the
/// derived test's checked specification, whichever a `HashMap` gave first.
/// Each process has its own hash seed, so the binary runs several times.
#[test]
fn property_let_type_is_the_same_in_every_run() {
    let input = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/lean_spec_let_checked_carriers/hoisted.cam");
    let tmp = tempfile::tempdir().expect("tempdir");
    let mut first = None;
    for run in 0..12 {
        let out = tmp.path().join(format!("run{run}"));
        let result = std::process::Command::new(env!("CARGO_BIN_EXE_cambrian-transpiler"))
            .arg(&input)
            .arg("-o")
            .arg(&out)
            .args(["--target", "evm"])
            .output()
            .expect("run transpiler");
        assert!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
        let tree = read_tree(&out);
        match &first {
            None => first = Some(tree),
            Some(first) => assert_eq!(first, &tree, "run {run} emitted a different project"),
        }
    }
    let first = first.unwrap();
    // The first typed use is `assume amount>(0 as u64)`.
    let test = &first["test/Probe.t.sol"];
    assert!(test.contains("uint64 amount = 258;"), "{test}");
}

/// The EVM test files of `src`, with its properties lowered.
fn evm_tests_of_properties(src: &str) -> String {
    let mut program = parse(src);
    let diags = cambrian_transpiler::validate::validate(&program);
    assert!(
        !diags.iter().any(|d| d.severity == cambrian_transpiler::validate::Severity::Error),
        "{diags:?}"
    );
    cambrian_transpiler::desugar::desugar_properties(&mut program);
    generate_evm_tests(&program, true, &InvariantConfig::default())
        .into_iter()
        .filter(|(path, _)| path.starts_with("test/"))
        .map(|(_, text)| text)
        .collect()
}

/// A derived test drops the property's `assume`s but keeps the `let` types
/// they fixed. Typed on its own, `amount` here became `U256` at `wide` and no
/// longer fitted `narrow`, so the accepted property panicked the generator.
#[test]
fn derived_test_keeps_the_property_let_type() {
    let sol = evm_tests_of_properties(
        r#"
        entity Probe {
            routes {
                #[factory_only] constructor() => []
                view wide(value: U256) -> U256 => [return(value)]
                view narrow(value: u8) -> u8 => [return(value)]
            }
            m_word: U256 {}
        }
        property "no instances" for Probe {
            let amount = 5
            let next = amount + 1
            assume amount > (0 as u8)
            call wide(amount)
            call narrow(amount)
            expect return amount
        }
        property "instances" (p: u8) for Probe {
            let bonus = 7
            assume bonus > p
            call wide(bonus)
            call narrow(bonus)
            expect return bonus
            test "three" { p: 3 }
            fuzz "small" { p in 0..5 }
        }
    "#,
    );
    assert_eq!(sol.matches("uint8 amount = 5;").count(), 1, "{sol}");
    assert_eq!(sol.matches("uint8 bonus = 7;").count(), 2, "{sol}");
    assert!(sol.contains(".wide(uint256(amount))") && sol.contains(".narrow(amount)"), "{sol}");
}

/// A `let` no property step types is still typed by the derived test's uses.
#[test]
fn plain_test_let_takes_its_first_use() {
    let sol = evm_tests_of_properties(
        r#"
        entity Probe {
            routes {
                #[factory_only] constructor() => []
                view narrow(value: u8) -> u8 => [return(value)]
            }
            m_word: U256 {}
        }
        test "plain" for Probe {
            let amount = 5
            call narrow(amount)
            expect return amount
        }
    "#,
    );
    assert!(sol.contains("uint8 amount = 5;"), "{sol}");
}
