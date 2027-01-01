// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! Plan `typed-call-failure-remap` (audit J, Pool AC-15):
//! `msg(args) ~> dest on revert throw …` aborts the route with the caller's
//! error when the call itself fails (a revert, failed funding, a target
//! without code, a reply that does not decode); a `false` reply keeps the
//! route's own check; the caller's own failures keep their codes.

#[path = "harness/fixture_exec.rs"]
mod fixture_exec;

use cambrian_transpiler::ast::{self, RouteAction};
use cambrian_transpiler::target::Target;
use cambrian_transpiler::validate::{check_target_compat, check_target_compat_with, LeanSettings, Severity};
use cambrian_transpiler::ProgramParser;
use fixture_exec::*;

const FIXTURE: &str = "typed_call_remap";

fn parse(source: &str) -> ast::Program {
    let mut p = ProgramParser::new().parse(source).expect("source must parse");
    ast::normalize_program_types(&mut p);
    p
}

fn errors(program: &ast::Program, target: Target, lean: LeanSettings) -> Vec<String> {
    check_target_compat_with(program, target, true, lean)
        .into_iter()
        .filter(|d| d.severity == Severity::Error)
        .map(|d| format!("[{}] {}", d.code, d.message))
        .collect()
}

const TOKEN: &str = r#"
extern entity Token {
    route transfer(to: address, n: U256) -> bool;
}
"#;

fn pool(body: &str) -> String {
    format!(
        "{TOKEN}entity Pool {{\n    routes {{\n        #[factory_only] constructor() => []\n{body}\n    }}\n}}\n"
    )
}

#[test]
fn on_revert_parses_and_wraps_the_send() {
    let p = parse(&pool(
        "        pay(t: Address<Token>, to: address) => [ var ok = transfer(to, 1) ~> t on revert throw 112; ]",
    ));
    let route = &p.entities[0].routes[1];
    let actions = route.body.all_actions();
    let RouteAction::OnRevert { action, throw } = actions[0] else { panic!("{:?}", actions[0]) };
    assert!(matches!(**action, RouteAction::VarCall { .. }));
    assert!(matches!(**throw, RouteAction::Throw { error_code: 112 }));
}

#[test]
fn on_and_revert_stay_identifiers() {
    let p = parse(
        r#"
entity Switch {
    routes {
        #[factory_only] constructor() => []
        pick(on: bool, revert: u64) -> u64 => [
            if on => [ return(revert) ] else [ return(0) ]
        ]
    }
}
"#,
    );
    assert_eq!(p.entities[0].routes[1].params[0].name, "on");
    assert_eq!(p.entities[0].routes[1].params[1].name, "revert");
}

#[test]
fn pretty_printing_round_trips() {
    let p = parse(&std::fs::read_to_string(fixture_dir(FIXTURE).join("Pool.cam")).unwrap());
    let printed = cambrian_transpiler::pretty::pretty_print(&p);
    assert!(printed.contains("~> t on revert throw 112;"), "{printed}");
    assert!(printed.contains("on revert throw Refused(to);"), "{printed}");
    let again = parse(&printed);
    assert_eq!(cambrian_transpiler::pretty::pretty_print(&again), printed);
}

#[test]
fn evm_lowers_to_a_checked_low_level_call() {
    let dir = scratch_copy(FIXTURE, "evm-text");
    transpile(&dir, "project.evm.yaml");
    let sol = std::fs::read_to_string(dir.join("evm/src/_pool_project.sol")).unwrap();
    for line in [
        "require(t != address(0), \"Cambrian EVM: zero send destination\");",
        "(bool _cam_tmp0, bytes memory _cam_tmp1) = t.call(abi.encodeCall(IToken.transfer, (to, 1)));",
        "if (!_cam_tmp0 || t.code.length == 0 || _cam_tmp1.length < 32 || !(abi.decode(_cam_tmp1, (uint256)) <= 1)) {",
        "revert(\"throw(112)\");",
        "ok = (abi.decode(_cam_tmp1, (uint256)) == 1);",
        "revert Refused(to);",
    ] {
        assert!(sol.contains(line), "missing `{line}`:\n{sol}");
    }
}

#[test]
fn lean_replaces_the_calls_error() {
    let dir = scratch_copy(FIXTURE, "lean-text");
    transpile(&dir, "project.lean.yaml");
    let routes = std::fs::read_to_string(dir.join("lean/Cambrian/Generated/PoolRoutes.lean")).unwrap();
    assert!(
        routes.contains(".mapError (fun _ => (Cambrian.ThrowCode.ofNat 112))"),
        "{routes}"
    );
    // A program receiver is still resolved inside the remapped block.
    assert!(routes.contains("| some id' => Refuser.Routes.transfer w id' ctx' to 1"), "{routes}");
}

fn has_e34(errors: &[String], needle: &str) -> bool {
    errors.iter().any(|e| e.starts_with("[E34]") && e.contains(needle))
}

#[test]
fn refused_where_there_is_no_synchronous_revert() {
    let p = parse(&pool(
        "        pay(t: Address<Token>, to: address) => [ var ok = transfer(to, 1) ~> t on revert throw 112; ]",
    ));
    for target in [Target::AckiNacki, Target::Native] {
        let es = errors(&p, target, LeanSettings::default());
        assert!(has_e34(&es, "asynchronous message"), "{target:?}: {es:?}");
    }
    assert!(errors(&p, Target::Evm, LeanSettings::default()).is_empty());
    assert!(errors(&p, Target::Lean, LeanSettings::default()).is_empty());
    let predictable = LeanSettings { predictable: true, ..LeanSettings::default() };
    assert!(has_e34(&errors(&p, Target::Lean, predictable), "predictable"));
}

#[test]
fn refused_shapes() {
    // A private route: an internal call has no revert to remap.
    let private = r#"
entity Pool {
    routes {
        #[factory_only] constructor() => []
        private bump(n: u64) => []
        go() => [ bump(1) ~> Pool.address() on revert throw 112 ]
    }
}
"#;
    let es = errors(&parse(private), Target::Evm, LeanSettings::default());
    assert!(has_e34(&es, "private"), "{es:?}");

    // A reply that is not a static scalar cannot be checked word by word.
    let record = r#"
record Pair { a: U256, b: U256 }
extern entity Oracle {
    route quote() -> Pair;
}
entity Pool {
    routes {
        #[factory_only] constructor() => []
        go(o: Address<Oracle>) => [ var q = quote() ~> o on revert throw 112; ]
    }
}
"#;
    let es = errors(&parse(record), Target::Evm, LeanSettings::default());
    assert!(has_e34(&es, "static scalar"), "{es:?}");

    // A receiver with no declared type: no signature to check the reply against.
    let untyped = r#"
entity Pool {
    routes {
        #[factory_only] constructor() => []
        go(d: address) => [ ping(1) ~> d on revert throw 112 ]
    }
}
"#;
    let es = errors(&parse(untyped), Target::Evm, LeanSettings::default());
    assert!(has_e34(&es, "no declared type"), "{es:?}");
}

#[test]
fn raw_sends_take_no_remap() {
    let raw = pool("        go(d: address) => [ ~> d with { value: 1 } on revert throw 112 ]");
    assert!(ProgramParser::new().parse(&raw).is_err());
}

#[test]
fn ac15_on_forge() {
    if !require_forge("typed call remap") {
        return;
    }
    let dir = scratch_copy(FIXTURE, "forge");
    transpile(&dir, "project.evm.yaml");
    let build = dir.join("evm");
    prepare_forge(&build, FIXTURE, &["RemapProbe.t.sol"]);
    let log = assert_forge_passes(&build, &[]);
    for name in [
        "test_a_token_returning_true_pays",
        "test_a_token_returning_false_is_112",
        "test_a_reverting_token_is_112",
        "test_the_caller_s_own_guard_keeps_its_code",
        "test_a_custom_error_carries_the_caller_s_argument",
        "test_a_second_leg_failing_after_the_first_is_112",
        "test_two_good_legs_swap",
        "test_a_program_token_s_revert_is_112",
        "test_malformed_reply_is_112",
        "test_target_without_code_is_112",
        "test_zero_target_keeps_the_callers_guard",
    ] {
        assert!(log.contains(&format!("[PASS] {name}()")), "{name} did not pass:\n{log}");
    }
    // Control: without the remap, the reverting token's own code escapes.
    let source = std::fs::read_to_string(dir.join("Pool.cam")).unwrap();
    let plain = source.replacen("~> t on revert throw 112;", "~> t;", 1);
    assert_ne!(plain, source);
    std::fs::write(dir.join("Pool.cam"), plain).unwrap();
    transpile(&dir, "project.evm.yaml");
    assert_forge_fails_with(&build, &["--match-test", "test_a_reverting_token_is_112"], "throw(7)");
}

#[test]
fn ac15_in_lean() {
    if !require_lake("typed call remap") {
        return;
    }
    let dir = scratch_copy(FIXTURE, "lake");
    transpile(&dir, "project.lean.yaml");
    let lean = dir.join("lean");
    assert_lake_builds(&lean);
    assert_proofs_check(&lean, &dir.join("Remap.lean"));
}

#[test]
fn unremapped_sends_are_unchanged() {
    // `check_target_compat` stays clean for an ordinary typed send.
    let p = parse(&pool("        pay(t: Address<Token>, to: address) => [ var ok = transfer(to, 1) ~> t; ]"));
    assert!(check_target_compat(&p, Target::Evm, true).iter().all(|d| d.severity != Severity::Error));
}
