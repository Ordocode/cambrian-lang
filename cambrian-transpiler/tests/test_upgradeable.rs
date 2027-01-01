// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! Upgradeable entities (P12c, SL-24): the F9 / E32 / L21 rules, operand
//! typing, and the emitted proxy shape. Runtime behaviour is under Forge in
//! `test_evm_forge::upgradeable_*`.

#[path = "harness/valid.rs"]
mod valid;

use cambrian_transpiler::project::Project;
use cambrian_transpiler::target::Target;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU32, Ordering};

const BASE: &str = r#"
error Unauthorized();
event Gen(value: u64);
event Wide(value: U256);

entity Box {
    identity m_id: u64
    routes {
        #[factory_only] constructor(admin: address) => []
        upgrade(target: address, codeHash: U256)
            where msg::sender == m_admin : throw Unauthorized() => [
                evm::upgradeTo(target, codeHash)
            ]
    }
    m_admin: address { in constructor(admin) => admin }
    m_gen: u64 { in constructor(_) => 0 }
    m_byte: u8 { in constructor(_) => 0 }
}

entity Plain {
    routes {
        #[factory_only] constructor() => []
        ping() => []
    }
    m_n: u64 { in ping() => m_n + 1 }
}
"#;

const EVM: &str = "allow_constructor_payable: false\n  uups_entities: [Box]";

fn project_with(source: &str, target: &str, evm: &str) -> Project {
    static N: AtomicU32 = AtomicU32::new(0);
    let dir: PathBuf = std::env::temp_dir().join(format!(
        "cambrian-upgradeable-{}-{}",
        std::process::id(),
        N.fetch_add(1, Ordering::Relaxed)
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("Box.cam"), source).unwrap();
    std::fs::write(
        dir.join("project.yaml"),
        format!(
            "name: box\ntarget: {target}\ndeterministic_addresses: true\noutput_dir: build/\nsources:\n  - Box.cam\nevm:\n  {evm}\n"
        ),
    )
    .unwrap();
    Project::load(&dir.join("project.yaml")).expect("load project")
}

fn errors(source: &str, target: Target, evm: &str) -> Vec<String> {
    let name = match target {
        Target::Lean => "lean",
        _ => "evm",
    };
    valid::project_errors(&project_with(source, name, evm), target)
}

fn assert_error(errs: &[String], code: &str, needle: &str) {
    assert!(
        errs.iter().any(|e| e.starts_with(code) && e.contains(needle)),
        "expected {code} containing {needle:?}, got:\n{}",
        errs.join("\n")
    );
}

#[test]
fn a_valid_plan_has_no_errors() {
    assert_eq!(errors(BASE, Target::Evm, EVM), Vec::<String>::new());
}

#[test]
fn the_fixture_validates() {
    let p = Project::load(
        &std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/upgradeable/project.yaml"),
    )
    .unwrap();
    valid::assert_valid(&p, Target::Evm);
}

#[test]
fn f9_checks_the_entity_lists() {
    let errs = errors(BASE, Target::Evm, "allow_constructor_payable: false\n  uups_entities: [Box, Nope]");
    assert_error(&errs, "F9", "`Nope` is not an entity of the program");
    let errs = errors(
        BASE,
        Target::Evm,
        "allow_constructor_payable: false\n  uups_entities: [Box]\n  erc1822_entities: [Box]",
    );
    assert_error(&errs, "F9", "`Box` is listed more than once");
    let errs = errors(BASE, Target::Evm, "uups_entities: [Box]");
    assert_error(&errs, "F9", "allow_constructor_payable: false");
}

#[test]
fn f9_checks_implementation_initial_state() {
    let entry = |member: &str, value: &str, emit: &str| {
        format!(
            "{EVM}\n  implementation_initial_state:\n    - entity: Box\n      member: {member}\n      value: {value}{emit}"
        )
    };
    assert_eq!(errors(BASE, Target::Evm, &entry("m_gen", "5", "\n      emit: Gen")), Vec::<String>::new());
    assert_error(&errors(BASE, Target::Evm, &entry("m_nope", "1", "")), "F9", "has no member `m_nope`");
    assert_error(&errors(BASE, Target::Evm, &entry("m_id", "1", "")), "F9", "identity member");
    assert_error(&errors(BASE, Target::Evm, &entry("m_admin", "1", "")), "F9", "must be an unsigned integer");
    assert_error(&errors(BASE, Target::Evm, &entry("m_byte", "256", "")), "F9", "256 does not fit in 8 bits");
    assert_error(
        &errors(BASE, Target::Evm, &entry("m_gen", "1", "\n      emit: Wide")),
        "F9",
        "event `Wide` must take exactly one parameter of the member's type",
    );
    let not_listed = "allow_constructor_payable: false\n  implementation_initial_state:\n    - entity: Plain\n      member: m_n\n      value: 1";
    assert_error(&errors(BASE, Target::Evm, not_listed), "F9", "`Plain` is not listed");
}

#[test]
fn e32_needs_the_entity_to_opt_in() {
    let errs = errors(BASE, Target::Evm, "allow_constructor_payable: false");
    assert_error(&errs, "E32", "`Box::upgrade`: `evm::upgradeTo` needs `Box` in `evm.uups_entities`");
    let errs = errors(BASE, Target::Evm, "allow_constructor_payable: false\n  erc1822_entities: [Box]");
    assert_error(&errs, "E32", "upgrades with `evm::upgradeToAndCall`");
}

#[test]
fn e32_in_single_file_mode() {
    let mut program = cambrian_transpiler::ProgramParser::new().parse(BASE).expect("parse");
    cambrian_transpiler::ast::normalize_program_types(&mut program);
    let diags = cambrian_transpiler::validate::validate_upgrades(None, &program, Target::Evm);
    assert!(diags.iter().any(|d| d.code == "E32" && d.message.contains("(project mode)")), "{diags:?}");
}

#[test]
fn e32_checks_routes_members_and_identity() {
    let view = BASE.replace("        upgrade(target", "        view upgrade(target");
    assert_error(&errors(&view, Target::Evm, EVM), "E32", "runs only in a state-changing route");
    let arity = BASE.replace("evm::upgradeTo(target, codeHash)", "evm::upgradeTo(target)");
    assert_error(&errors(&arity, Target::Evm, EVM), "E32", "takes 2 arguments, found 1");
    // `_initialized` is every EVM contract's (E33), not only an upgradeable one's.
    let member = BASE.replace("m_byte: u8", "_initialized: u8");
    assert_error(&errors(&member, Target::Evm, EVM), "E33", "`Box._initialized`: the EVM contract of `Box` already declares");
    let route = BASE.replace("        upgrade(target", "        initialize(target");
    assert_error(&errors(&route, Target::Evm, EVM), "E32", "`Box::initialize`: this route name is reserved");
    let ident = BASE.replace("identity m_id: u64", "identity m_id: String");
    assert_error(&errors(&ident, Target::Evm, EVM), "E32", "must be one static ABI word");
}

#[test]
fn initialize_is_free_under_erc1822() {
    let src = BASE
        .replace("evm::upgradeTo(target, codeHash)", "evm::upgradeToAndCall(target, b\"\")")
        .replace("        upgrade(target", "        initialize(target");
    assert_eq!(
        errors(&src, Target::Evm, "allow_constructor_payable: false\n  erc1822_entities: [Box]"),
        Vec::<String>::new()
    );
}

#[test]
fn operands_are_typed() {
    let bad = BASE.replace("evm::upgradeTo(target, codeHash)", "evm::upgradeTo(codeHash, codeHash)");
    assert_error(&errors(&bad, Target::Evm, EVM), "Y01", "");
    let bad = BASE.replace("evm::upgradeTo(target, codeHash)", "evm::upgradeTo(target, true)");
    assert_error(&errors(&bad, Target::Evm, EVM), "Y01", "");
}

#[test]
fn l21_on_lean() {
    let errs = errors(BASE, Target::Lean, EVM);
    assert_error(&errs, "L21", "`Box::upgrade`: `evm::upgradeTo` has no Lean lowering");
}

#[test]
fn lean_ignores_the_evm_settings() {
    let src = BASE.replace(
        "            where msg::sender == m_admin : throw Unauthorized() => [\n                evm::upgradeTo(target, codeHash)\n            ]",
        "            where msg::sender == m_admin : throw Unauthorized() => []",
    );
    assert_eq!(errors(&src, Target::Lean, EVM), Vec::<String>::new());
}

#[test]
fn no_upgrade_names_are_reserved_without_an_opt_in() {
    let src = BASE
        .replace("            where msg::sender == m_admin : throw Unauthorized() => [\n                evm::upgradeTo(target, codeHash)\n            ]", "            => []")
        .replace("        upgrade(target", "        proxiableUUID(target");
    assert_eq!(errors(&src, Target::Evm, "allow_constructor_payable: false"), Vec::<String>::new());
}

#[test]
fn only_opted_in_entities_get_a_proxy() {
    let p = project_with(BASE, "evm", EVM);
    let code = cambrian_transpiler::codegen::gen_evm_solidity_project(
        &p.merged,
        true,
        false,
        &p.config.resolved_evm().upgrade_plan(),
    );
    assert!(code.contains("contract __CamProxy_Box {"), "{code}");
    assert!(!code.contains("__CamProxy_Plain"), "{code}");
    assert!(code.contains("_initialImplementations[keccak256(\"Box\")] = address(new Box());"), "{code}");
    assert!(code.contains("_storeCreationCode(keccak256(\"Box\"), type(__CamProxy_Box).creationCode);"), "{code}");
    assert!(code.contains("_storeCreationCode(keccak256(\"Plain\"), type(Plain).creationCode);"), "{code}");
    assert!(code.contains("    uint64 public m_id;\n"), "identity in storage: {code}");
    assert!(code.contains("uint64 public immutable m_id") == false, "{code}");
    let fingerprint = "keccak256(bytes(\"cambrian-storage-layout-v1;0:0:20:value:_factory:address;0:20:8:value:m_id:u64;1:0:20:value:m_admin:address;1:20:8:value:m_gen:u64;1:28:1:value:m_byte:u8;1:29:1:value:_initialized:bool\"))";
    assert!(code.contains(fingerprint), "{code}");
    let plain = cambrian_transpiler::codegen::gen_evm_solidity_opts(&p.merged, true, false);
    assert!(!plain.contains("__CamProxy") && !plain.contains("I__CamUpgradeable"), "{plain}");
}
