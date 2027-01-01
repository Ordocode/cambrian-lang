// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

#[path = "harness/fixture_exec.rs"]
mod fixture_exec;

use cambrian_transpiler::{ast::*, pretty::pretty_print, target::Target, validate, ProgramParser};

const SOURCE: &str = include_str!("fixtures/explicit_invariant_construction/Roster.cam");

#[test]
fn lean_explicit_setup_is_nonvacuous_even_when_action_reverts_are_allowed() {
    use cambrian_transpiler::codegen::{lean::LeanBackend, OutputBackend};
    let project = cambrian_transpiler::project::Project::load(&std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/explicit_invariant_construction/project.lean.yaml")).unwrap();
    let files = LeanBackend::default().gen_project(&project);
    let spec = &files.iter().find(|(p, _)| p.ends_with("RosterSpec.lean")).unwrap().1;
    assert!(spec.contains("okAnd (Roster.Routes.constructor w inst { ctx with sender := (51 : Cambrian.Address), origin := (51 : Cambrian.Address) } (17 : Cambrian.Address) (34 : Cambrian.Address) 7)"), "{spec}");
    assert!(!spec.contains("okImplies (Roster.Routes.constructor"), "{spec}");
}

fn parse(source: &str) -> Program {
    let mut p = ProgramParser::new().parse(source).expect("construct must parse");
    normalize_program_types(&mut p);
    p
}

#[test]
fn explicit_construction_roundtrips_and_validates_for_both_targets() {
    let p = parse(SOURCE);
    let rendered = pretty_print(&p);
    assert!(rendered.contains("construct("));
    let reparsed = parse(&rendered);
    assert_eq!(p.invariants[0].constructions, reparsed.invariants[0].constructions);
    for target in [Target::Evm, Target::Lean] {
        let mut diags = validate::validate(&p);
        diags.extend(validate::check_target_compat(&p, target, true));
        assert!(!diags.iter().any(|d| d.code == "I19" || d.code == "I20"), "{diags:?}");
    }
}

#[test]
fn invalid_construction_is_rejected_before_codegen() {
    for replacement in [
        "construct(0x11, 0x22)",
        "construct(0x11, 0x22, 256)",
        "construct(0x11, 0x22, true)",
        "construct(0x11, 0x22, missing)",
        "construct(0x11, 0x22, 1 + 2)",
        "construct(0x10000000000000000000000000000000000000000, 0x22, 7)",
        "construct(0x11, 0x22, 7) construct(0x11, 0x22, 7)",
        "construct(0x11, 0x22, 7) init { m_count: 0 }",
    ] {
        let p = parse(&SOURCE.replace("construct(0x11, 0x22, 7)", replacement));
        let diags = validate::validate(&p);
        assert!(diags.iter().any(|d| d.code == "I19"), "{replacement}: {diags:?}");
    }
}

#[test]
fn explicit_deployer_is_required_and_must_be_closed() {
    for replacement in ["", "deploy { missing }", "deploy { 0x33, 0x44 }"] {
        let p = parse(&SOURCE.replace("deploy { 0x33 }", replacement));
        assert!(validate::validate(&p).iter().any(|d| d.code == "I19"));
    }
}

#[test]
fn unsupported_setup_semantics_are_rejected_explicitly() {
    for source in [
        SOURCE.replace("for Roster", "for { r: Roster }"),
        SOURCE.replace("m_limit: u8", "identity id: u8\n m_limit: u8"),
        SOURCE.replace("=> limit", "=> { if msg::sender == a { limit } else { 0 } }"),
        SOURCE.replace("=> limit", "=> helper(limit)"),
        SOURCE.replace("deploy { 0x33 }", "deploy { 0x33 } ctx { msg::sender: 0x33 }"),
        SOURCE.replace("constructor(a: address, b: address, limit: u8)", "seed(a: address, b: address, limit: u8)"),
    ] {
        let p = parse(&source);
        assert!(validate::validate(&p).iter().any(|d| d.code == "I19"), "{source}");
    }
}

#[test]
fn catalog_setup_and_predicates_survive_empty_instantiation() {
    let mut p = parse(SOURCE);
    let mut supplemental = p.invariants[0].clone();
    supplemental.name = "instantiation".into();
    supplemental.instantiates = Some("explicit roster".into());
    supplemental.constructions.clear();
    supplemental.checks.clear();
    p.invariants.push(supplemental);
    cambrian_transpiler::merge_catalog::merge_catalog_instantiations(&mut p);
    assert_eq!(p.invariants[0].constructions, p.invariants[1].constructions);
    assert_eq!(p.invariants[0].checks, p.invariants[1].checks);
}

#[test]
fn unsupported_targets_cannot_silently_ignore_construction() {
    let p = parse(SOURCE);
    for target in [Target::Native, Target::Wasm, Target::AckiNacki] {
        assert!(validate::check_target_compat(&p, target, true).iter().any(|d| d.code == "I20"));
    }
}

#[test]
fn explicit_construction_cannot_replace_catalog_checks() {
    let mut p = parse(SOURCE);
    let mut supplemental = p.invariants[0].clone();
    supplemental.name = "instantiation".into();
    supplemental.instantiates = Some("explicit roster".into());
    supplemental.checks = vec![Expr::new(ExprKind::BoolLiteral(true))];
    p.invariants.push(supplemental);
    cambrian_transpiler::merge_catalog::merge_catalog_instantiations(&mut p);
    assert!(p.invariants[1].checks.contains(&p.invariants[0].checks[0]));
    assert!(p.invariants[1].checks.contains(&Expr::new(ExprKind::BoolLiteral(true))));
}

const FIXTURE: &str = "explicit_invariant_construction";
const VALID_SETUP: &str = "construct(0x11, 0x22, 7)";

/// Duplicate keys: well-typed but rejected by the constructor (`throw 101`).
fn rejected_setup_copy(tag: &str) -> std::path::PathBuf {
    assert_eq!(SOURCE.matches(VALID_SETUP).count(), 1);
    let dir = fixture_exec::scratch_copy(FIXTURE, tag);
    std::fs::write(dir.join("Roster.cam"), SOURCE.replace(VALID_SETUP, "construct(0x11, 0x11, 7)")).unwrap();
    dir
}

#[test]
fn explicit_setup_runs_in_forge_and_rejected_setup_fails() {
    if !fixture_exec::require_forge(FIXTURE) {
        return;
    }
    let dir = fixture_exec::scratch_copy(FIXTURE, "forge");
    fixture_exec::transpile(&dir, "project.yaml");
    let build = dir.join("build");
    fixture_exec::prepare_forge(&build, FIXTURE, &["SetupProbe.t.sol"]);
    fixture_exec::assert_forge_passes(&build, &["-vv"]);

    let negative = rejected_setup_copy("forge-negative");
    fixture_exec::transpile(&negative, "project.yaml");
    let build = negative.join("build");
    fixture_exec::prepare_forge(&build, FIXTURE, &[]);
    fixture_exec::assert_forge_fails_with(&build, &["-vv"], "throw(101)");
}

#[test]
fn explicit_setup_lean_builds_and_rejection_is_proved() {
    if !fixture_exec::require_lake(FIXTURE) {
        return;
    }
    let dir = fixture_exec::scratch_copy(FIXTURE, "lake");
    fixture_exec::transpile(&dir, "project.lean.yaml");
    fixture_exec::assert_lake_builds(&dir.join("lean"));

    let negative = rejected_setup_copy("lake-negative");
    fixture_exec::transpile(&negative, "project.lean.yaml");
    let lean = negative.join("lean");
    fixture_exec::assert_lake_builds(&lean);
    fixture_exec::assert_proofs_check(&lean, &negative.join("SetupProofs.lean"));
}
