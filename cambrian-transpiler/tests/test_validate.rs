// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

use cambrian_transpiler::target::Target;
use cambrian_transpiler::validate::{
    check_target_compat, check_target_compat_with, validate, Diagnostic, LeanSettings, Severity,
};

fn parse(src: &str) -> cambrian_transpiler::ast::Program {
    let mut program = cambrian_transpiler::ProgramParser::new()
        .parse(src)
        .unwrap_or_else(|e| panic!("Parse error: {e}"));
    cambrian_transpiler::ast::normalize_program_types(&mut program);
    program
}

fn errors(src: &str) -> Vec<&'static str> {
    let prog = parse(src);
    validate(&prog)
        .into_iter()
        .filter(|d| d.severity == Severity::Error)
        .map(|d| d.code)
        .collect()
}

fn warnings(src: &str) -> Vec<&'static str> {
    let prog = parse(src);
    validate(&prog)
        .into_iter()
        .filter(|d| d.severity == Severity::Warning)
        .map(|d| d.code)
        .collect()
}

fn has_error(src: &str, code: &str) -> bool {
    errors(src).contains(&code)
}

fn has_warning(src: &str, code: &str) -> bool {
    warnings(src).contains(&code)
}

fn no_errors(src: &str) {
    let errs = errors(src);
    assert!(errs.is_empty(), "Expected no errors, got: {:?}", errs);
}

// ===================================================================
// Valid programs have no errors
// ===================================================================

#[test]
fn valid_simple_entity() {
    no_errors("entity E { routes { go() => [] } m_x: u64 { in go() => 0 } }");
}

#[test]
fn valid_with_pure_fn() {
    no_errors("pure fn f(x: u64) -> u64 { x }\nentity E { routes { go() => [] } m_x: u64 { in go() => f(1) } }");
}

#[test]
fn valid_temporal_ref() {
    no_errors(
        "entity E { routes { go() => [] } m_a: u64 { in go() => 1 } m_b: u64 { in go() => ^m_a } }",
    );
}

#[test]
fn valid_view_route() {
    no_errors("entity E { routes { view get() -> u64 => [return(0)] } m_x: u64 {} }");
}

#[test]
fn valid_pure_route() {
    no_errors("entity E { routes { pure calc(x: u64) -> u64 => [return(x)] } m_x: u64 {} }");
}

#[test]
fn valid_where_clause() {
    no_errors(
        "entity E { routes { go(x: u64) where x > 0 : throw 1 => [] } m_x: u64 { in go(x) => x } }",
    );
}

#[test]
fn valid_from_clause() {
    no_errors("entity E { routes { go() from Admin() => [] } m_x: u64 { in go() => 0 } }");
}

#[test]
fn valid_match_in_pure() {
    no_errors("pure fn f(x: u64) -> u64 { match x { 0 => 1, _ => x } }\nentity E { m_x: u64 {} }");
}

// ===================================================================
// Temporal reference errors
// ===================================================================

#[test]
fn temporal_ref_to_self_is_cycle() {
    assert!(has_error(
        "entity E { routes { go() => [] } m_x: u64 { in go() => ^m_x } }",
        "V3",
    ));
}

#[test]
fn temporal_cycle_is_error() {
    assert!(has_error(
        "entity E { routes { go() => [] } m_a: u64 { in go() => ^m_b } m_b: u64 { in go() => ^m_a } }",
        "V3",
    ));
}

#[test]
fn temporal_ref_to_undefined_member() {
    assert!(has_error(
        "entity E { routes { go() => [] } m_x: u64 { in go() => ^m_nonexistent } }",
        "V3",
    ));
}

#[test]
fn transform_for_unknown_route_is_error() {
    assert!(has_error(
        "entity E { routes { go() => [] } m_x: u64 { in nonexistent() => 0 } }",
        "V1",
    ));
}

// ===================================================================
// Purity violations (V4)
// ===================================================================

#[test]
fn pure_fn_accessing_msg_is_error() {
    assert!(has_error(
        "pure fn f() -> u64 { msg::sender }\nentity E { m_x: u64 {} }",
        "V4",
    ));
}

#[test]
fn pure_fn_using_temporal_is_error() {
    assert!(has_error(
        "pure fn f() -> u64 { ^m_x }\nentity E { m_x: u64 {} }",
        "V4",
    ));
}

#[test]
fn pure_fn_using_macro_is_error() {
    assert!(has_error(
        "pure fn f() -> u64 { @m() }\nentity E { macro m() -> u64 = { 42 } m_x: u64 {} }",
        "V4",
    ));
}

// EVM-target intrinsic purity (Batch 1):
// `evm::sha256` and `evm::ripemd160` are deterministic precompile
// hashes — they may appear inside `pure fn`. `evm::balance` reads live
// state and `evm::blockhash` reads block context — both are impure.

#[test]
fn pure_fn_using_evm_sha256_is_ok() {
    no_errors(
        "pure fn h(a: U256, b: U256) -> U256 { evm::sha256(a, b) }\n\
         entity E { routes { go() => [] } m_x: U256 { in go() => h(1, 2) } }",
    );
}

#[test]
fn pure_fn_using_evm_ripemd160_is_ok() {
    no_errors(
        "pure fn h(a: U256) -> U256 { evm::ripemd160(a) }\n\
         entity E { routes { go() => [] } m_x: U256 { in go() => h(7) } }",
    );
}

/// LANGUAGE.md lists `evm::keccak256` as pure (hardening fixture
/// `cumulative-merkle-rewards`: a Merkle leaf hashed in a `pure fn`).
#[test]
fn pure_fn_using_evm_keccak256_is_ok() {
    no_errors(
        "record Leaf { who: address, amount: U256 }\n\
         pure fn leaf(who: address, amount: U256) -> U256 { evm::keccak256(Leaf { who: who, amount: amount }) }\n\
         entity E { routes { go(a: address) => [] } m_x: U256 { in go(a) => leaf(a, 2) } }",
    );
}

/// An `evm::` action other than the two upgrade actions does not exist; the
/// diagnostic says so instead of asking for a `use evm` import V21 refuses.
#[test]
fn unknown_evm_action_is_named_not_an_import() {
    let prog = parse("entity E { routes { go() => [ evm::requireProxy() ] } }");
    let msgs: Vec<String> = validate(&prog)
        .into_iter()
        .filter(|d| d.code == "V22")
        .map(|d| d.message)
        .collect();
    assert!(
        msgs.len() == 1 && msgs[0].contains("`evm::requireProxy`") && msgs[0].contains("not an EVM action") && !msgs[0].contains("use evm' import"),
        "{msgs:?}"
    );
}

#[test]
fn pure_fn_using_evm_balance_is_error() {
    assert!(has_error(
        "pure fn h(addr: address) -> U256 { evm::balance(addr) }\n\
         entity E { m_x: U256 {} }",
        "V4",
    ));
}

#[test]
fn pure_fn_using_evm_blockhash_is_error() {
    assert!(has_error(
        "pure fn h(n: U256) -> U256 { evm::blockhash(n) }\n\
         entity E { m_x: U256 {} }",
        "V4",
    ));
}

// ===================================================================
// View route errors (V9)
// ===================================================================

#[test]
fn view_route_with_state_modification_is_error() {
    assert!(has_error(
        "entity E { routes { view get() => [] } m_x: u64 { in get() => 1 } }",
        "V9",
    ));
}

// ===================================================================
// Undefined reference errors (V8)
// ===================================================================

#[test]
fn undefined_pure_fn_call_is_error() {
    assert!(has_error(
        "entity E { routes { go() => [] } m_x: u64 { in go() => nonexistent_fn(1) } }",
        "V8",
    ));
}

#[test]
fn defined_pure_fn_call_is_ok() {
    no_errors(
        "pure fn helper(x: u64) -> u64 { x }\nentity E { routes { go() => [] } m_x: u64 { in go() => helper(1) } }",
    );
}

// ===================================================================
// Pure route errors (V010, V011)
// ===================================================================

#[test]
fn pure_route_with_member_transform_is_error() {
    assert!(has_error(
        "entity E { routes { pure calc() => [] } m_x: u64 { in calc() => 42 } }",
        "V10",
    ));
}

#[test]
fn pure_route_with_state_read_is_error() {
    assert!(has_error(
        "entity E { routes { pure calc() -> u64 => [return(m_x)] } m_x: u64 {} }",
        "V11",
    ));
}

#[test]
fn pure_route_with_msg_is_error() {
    assert!(has_error(
        "entity E { routes { pure calc() -> u64 => [return(msg::sender)] } m_x: u64 {} }",
        "V11",
    ));
}

#[test]
fn pure_route_with_sys_is_error() {
    assert!(has_error(
        "entity E { routes { pure calc() -> u64 => [return(sys::now)] } m_x: u64 {} }",
        "V11",
    ));
}

#[test]
fn pure_route_with_temporal_is_error() {
    assert!(has_error(
        "entity E { routes { pure calc() -> u64 => [return(^m_x)] } m_x: u64 {} }",
        "V11",
    ));
}

#[test]
fn pure_route_with_macro_is_error() {
    assert!(has_error(
        "entity E { macro h() -> u64 = { 42 } routes { pure calc() -> u64 => [return(@h())] } m_x: u64 {} }",
        "V11",
    ));
}

#[test]
fn pure_route_with_only_params_is_ok() {
    no_errors("entity E { routes { pure calc(x: u64) -> u64 => [return(x + 1)] } m_x: u64 {} }");
}

// ===================================================================
// Linting: unused members (W1)
// ===================================================================

#[test]
fn lint_unused_member_warns() {
    assert!(has_warning(
        "entity E { routes { go() => [] } m_x: u64 {} }",
        "W1",
    ));
}

#[test]
fn lint_used_member_no_warn() {
    assert!(!has_warning(
        "entity E { routes { go() => [] } m_x: u64 { in go() => 0 } }",
        "W1",
    ));
}

// ===================================================================
// Linting: unused pure fns (W2)
// ===================================================================

#[test]
fn lint_unused_pure_fn_warns() {
    assert!(has_warning(
        "pure fn unused(x: u64) -> u64 { x }\nentity E { m_x: u64 {} }",
        "W2",
    ));
}

#[test]
fn lint_used_pure_fn_no_warn() {
    assert!(!has_warning(
        "pure fn helper(x: u64) -> u64 { x }\nentity E { routes { go() => [] } m_x: u64 { in go() => helper(1) } }",
        "W2",
    ));
}

// ===================================================================
// Linting: unused constants (W3)
// ===================================================================

#[test]
fn lint_unused_const_warns() {
    assert!(has_warning(
        "entity E { const UNUSED: u64 = 42 m_x: u64 {} }",
        "W3",
    ));
}

#[test]
fn lint_used_const_no_warn() {
    assert!(!has_warning(
        "entity E { const K: u64 = 42 routes { go() => [] } m_x: u64 { in go() => K } }",
        "W3",
    ));
}

// ===================================================================
// Complex scenarios
// ===================================================================

#[test]
fn valid_complex_entity() {
    no_errors(
        r#"
pure fn helper(x: u64, y: u64) -> u64 { x + y }

record Data { value: u64, flag: bool }

enum Status { Active, Done }

type Balance = u128

entity Complex {
    const MAX: u64 = 100

    macro get_max() -> u64 = { MAX }

    routes {
        setup(val: u64) where val < MAX : throw 1 => []
        view get_val() -> u64 => [return(m_value)]
        pure compute(a: u64, b: u64) -> u64 => [return(helper(a, b))]
    }

    m_value: u64 {
        in setup(val) => val
    }

    m_status: Status {
        in setup(_) => Status::Active
    }
}
"#,
    );
}

#[test]
fn multiple_entities_validate_independently() {
    no_errors(
        r#"
entity A {
    routes { go() => [] }
    m_x: u64 { in go() => 1 }
}
entity B {
    routes { run() => [] }
    m_y: bool { in run() => true }
}
"#,
    );
}

#[test]
fn let_in_route_body_validates() {
    no_errors(
        r#"
pure fn double(x: u64) -> u64 { x * 2 }
entity E {
    routes {
        act(x: u64) -> u64 => [
            let result = double(x);
            return(result)
        ]
    }
    m_x: u64 { in act(x) => x }
}
"#,
    );
}

#[test]
fn conditional_route_action_validates() {
    no_errors(
        r#"
entity E {
    routes {
        act(x: u64) -> u64 => [
            if x > 10 => [
                return(x)
            ] else [
                return(0)
            ]
        ]
    }
    m_x: u64 { in act(x) => x }
}
"#,
    );
}

#[test]
fn expect_return_after_deploy_rejected_t5() {
    let diags = validate(&parse(
        r#"
entity E {
    identity m_id: u64
    routes {
        constructor() => []
        get() -> u64 => [ return(m_x) ]
    }
    m_x: u64 { in constructor() => 1 }
}

test "ret after deploy" for E {
    call get()
    deploy e = E() with { m_id: 1 }
    expect return 1
}
"#,
    ));
    assert!(
        diags
            .iter()
            .any(|d| d.code == "T5" && d.message.contains("after 'deploy'")),
        "{diags:#?}"
    );
}

#[test]
fn conditional_route_action_without_else_rejected_v67() {
    let diags = validate(&parse(
        r#"
entity E {
    routes {
        act(x: u64) -> u64 => [
            if x > 10 => [
                return(x)
            ]
        ]
    }
    m_x: u64 { in act(x) => x }
}
"#,
    ));
    assert!(
        diags
            .iter()
            .any(|d| d.code == "V67" && d.message.contains("'act'")),
        "{diags:#?}"
    );
}

#[test]
fn nested_expr_in_transform_validates() {
    no_errors(
        r#"
entity E {
    routes { go(x: u64) => [] }
    m_x: u64 {
        in go(x) => {
            let a = x + 1;
            let b = a * 2;
            if b > 10 { b } else { 0 }
        }
    }
}
"#,
    );
}

#[test]
fn for_range_in_pure_fn_validates() {
    no_errors(
        r#"
pure fn sum(n: u64) -> Vec<u64> {
    for x in 0..n { x + 1 }
}
entity E { m_x: u64 {} }
"#,
    );
}

#[test]
fn option_destructure_validates() {
    no_errors(
        r#"
pure fn unwrap_or(opt: Option<u64>, default_val: u64) -> u64 {
    match opt { some(v) => v, none => default_val }
}
entity E { m_x: u64 {} }
"#,
    );
}

// ===================================================================
// Gap 5: V11 — Send action inside pure route
// ===================================================================

#[test]
fn pure_route_with_send_is_error() {
    assert!(has_error(
        "entity E { routes { pure calc(x: u64) => [go(x) ~> Target.address()] } m_x: u64 {} }",
        "V11",
    ));
}

#[test]
fn pure_route_send_dest_member_ref_is_error() {
    assert!(has_error(
        r#"entity E { routes { pure calc(x: u64) => [go(x) ~> m_target] } m_target: address {} m_x: u64 {} }"#,
        "V11",
    ));
}

#[test]
fn pure_route_conditional_with_send_is_error() {
    assert!(has_error(
        r#"entity E { routes { pure calc(x: u64) => [ if x > 0 => [go(x) ~> Target.address()] ] } m_x: u64 {} }"#,
        "V11",
    ));
}

// ===================================================================
// Effects in pure routes
// ===================================================================

#[test]
fn pure_route_with_effect_is_error() {
    assert!(has_error(
        r#"use gosh entity E { routes { pure calc(x: u64) => [ gosh::rawReserve(x, 0) ] } m_x: u64 {} }"#,
        "V11",
    ));
}

#[test]
fn pure_route_conditional_with_effect_is_error() {
    assert!(has_error(
        r#"use gosh entity E { routes { pure calc(x: u64) => [ if x > 0 => [gosh::rawReserve(x, 0)] ] } m_x: u64 {} }"#,
        "V11",
    ));
}

#[test]
fn non_pure_route_with_effect_is_ok() {
    no_errors(
        r#"use gosh entity E { routes { withdraw(amount: u64) => [ gosh::rawReserve(amount, 0) ] } m_x: u64 {} }"#,
    );
}

// ===================================================================
// Gap 6: is_const_expr — hex, binary, string, bytes, bool literals
// ===================================================================

#[test]
fn const_hex_literal_is_valid() {
    no_errors("entity E { const X: u64 = 0xFF m_x: u64 {} }");
}

#[test]
fn const_bin_literal_is_valid() {
    no_errors("entity E { const X: u64 = 0b1010 m_x: u64 {} }");
}

#[test]
fn const_string_literal_is_valid() {
    no_errors(r#"entity E { const X: String = "hello" m_x: u64 {} }"#);
}

#[test]
fn const_bytes_literal_is_valid() {
    no_errors(r#"entity E { const X: Vec<u8> = 0x48656C6C6F m_x: u64 {} }"#);
}

#[test]
fn const_bool_literal_is_valid() {
    no_errors("entity E { const X: bool = true m_x: u64 {} }");
}

#[test]
fn const_non_literal_is_error() {
    assert!(has_error(
        "entity E { const X: u64 = m_x m_x: u64 {} }",
        "V7",
    ));
}

#[test]
fn const_fn_call_is_error() {
    assert!(has_error(
        "pure fn f() -> u64 { 1 }\nentity E { const X: u64 = f() m_x: u64 {} }",
        "V7",
    ));
}

// ===================================================================
// Gap 10: Expr::new(ExprKind::For) scope extension in purity check
// ===================================================================

#[test]
fn for_loop_var_is_in_scope_in_pure_fn() {
    no_errors(
        r#"
pure fn process(items: Vec<u64>) -> Vec<u64> {
    for item in items { item + 1 }
}
entity E { m_x: u64 {} }
"#,
    );
}

#[test]
fn for_loop_var_shadows_outer_in_pure_fn() {
    no_errors(
        r#"
pure fn process(items: Vec<u64>) -> Vec<u64> {
    let offset = 0;
    for item in items { item + offset }
}
entity E { m_x: u64 {} }
"#,
    );
}

#[test]
fn for_range_body_can_use_range_var_in_pure() {
    no_errors(
        r#"
pure fn seq(n: u64) -> Vec<u64> {
    for i in 0..n { i * 2 }
}
entity E { m_x: u64 {} }
"#,
    );
}

#[test]
fn for_body_using_msg_in_pure_fn_is_error() {
    assert!(has_error(
        r#"
pure fn bad(items: Vec<u64>) -> Vec<u64> {
    for item in items { msg::sender }
}
entity E { m_x: u64 {} }
"#,
        "V4"
    ));
}

#[test]
fn for_body_using_temporal_in_pure_fn_is_error() {
    assert!(has_error(
        r#"
pure fn bad(items: Vec<u64>) -> Vec<u64> {
    for item in items { ^m_x }
}
entity E { m_x: u64 {} }
"#,
        "V4"
    ));
}

#[test]
fn pure_route_with_let_and_return_is_ok() {
    no_errors(
        r#"
entity E {
    routes {
        pure double(x: u64) -> u64 => [
            let result = x + x;
            return(result)
        ]
    }
    m_x: u64 {}
}
"#,
    );
}

// ===================================================================
// V16-V17: Identity member constraints
// ===================================================================

#[test]
fn identity_member_valid() {
    no_errors(
        r#"
entity Vault {
    routes { constructor() => [] }
    identity m_id: u64
    m_balance: u64 {
        in constructor() => 0
    }
}
"#,
    );
}

#[test]
fn identity_member_no_w1_warning() {
    let src = r#"
entity Vault {
    identity m_id: u64
}
"#;
    assert!(
        !has_warning(src, "W1"),
        "identity member should not trigger W1 unused warning"
    );
}

// V16 is defense-in-depth: grammar already prevents transforms on identity members.
// Verify that identity + regular members coexist without V16 errors.
#[test]
fn identity_member_coexists_with_regular_transforms() {
    no_errors(
        r#"
entity Vault {
    routes { setId(new_id: u64) => [] }
    identity m_id: u64
    m_count: u64 {
        in setId(_) => 0
    }
}
"#,
    );
}

#[test]
fn identity_member_multiple_valid() {
    no_errors(
        r#"
entity MultiId {
    identity m_owner: address
    identity m_nonce: u64
}
"#,
    );
}

#[test]
fn rescue_deploy_is_valid() {
    assert!(
        !has_error(
            r#"
entity Factory {
    routes {
        create(id: u64) => [
            rescue vault_deploy: deploy Vault with { value: 1000000, stateInit: Vault.state(code, id) }
        ]
        recover vault_deploy(body: CamData) => []
    }
}
"#,
            "V25"
        ),
        "rescue deploy must be allowed (V25 removed)"
    );
}

#[test]
fn rescue_plain_transfer_is_valid() {
    assert!(
        !has_error(
            r#"
entity Wallet {
    routes {
        send(dest: address, amount: u128) => [
            rescue send_failed: ~> dest with { value: amount }
        ]
        recover send_failed(body: CamData) => []
    }
}
"#,
            "V25"
        ),
        "rescue plain transfer must be allowed (V25 removed)"
    );
}

#[test]
fn rescue_with_bounce_false_is_error() {
    assert!(
        has_error(
            r#"
entity Wallet {
    routes {
        send(dest: address, amount: u128) => [
            rescue send_failed: transfer(amount) ~> dest with { bounce: false }
        ]
        transfer(amount: u128) => []
        recover send_failed(body: CamData) => []
    }
}
"#,
            "V26"
        ),
        "rescue with bounce: false must be rejected"
    );
}

#[test]
fn rescue_with_bounce_true_is_valid() {
    assert!(
        !has_error(
            r#"
entity Wallet {
    routes {
        send(dest: address, amount: u128) => [
            rescue send_failed: transfer(amount) ~> dest with { bounce: true }
        ]
        transfer(amount: u128) => []
        recover send_failed(body: CamData) => []
    }
}
"#,
            "V26"
        ),
        "rescue with bounce: true must be accepted"
    );
}

#[test]
fn rescue_without_bounce_option_is_valid() {
    assert!(
        !has_error(
            r#"
entity Wallet {
    routes {
        send(dest: address, amount: u128) => [
            rescue send_failed: transfer(amount) ~> dest
        ]
        transfer(amount: u128) => []
        recover send_failed(body: CamData) => []
    }
}
"#,
            "V26"
        ),
        "rescue without explicit bounce option must be accepted (default is true)"
    );
}

// ===== V27: Mixed phased and unphased items in route body =====

#[test]
fn validate_mixed_phases_and_actions_produces_error() {
    assert!(
        has_error(
            r#"
entity E {
    routes {
        foo() => [
            step: [ gosh::commit() ]
            gosh::exit(0)
        ]
    }
}
"#,
            "V54"
        ),
        "Mixing phases and bare actions should produce V54 error"
    );
}

#[test]
fn validate_all_phases_no_error() {
    assert!(
        !has_error(
            r#"
entity E {
    routes {
        foo() => [
            a: [ gosh::commit() ]
            b: [ gosh::exit(0) ]
        ]
    }
}
"#,
            "V27"
        ),
        "All phases should not produce V27 error"
    );
}

#[test]
fn validate_all_actions_no_error() {
    assert!(
        !has_error(
            r#"
entity E {
    routes {
        foo() => [
            gosh::commit()
            gosh::exit(0)
        ]
    }
}
"#,
            "V27"
        ),
        "All bare actions should not produce V27 error"
    );
}

// ===================================================================
// Bug-fix regression tests
// ===================================================================

// Bug: RecordUpdate base expression skipped by or-pattern in walkers.
// `undefined_var` in the base must produce V8.
#[test]
fn record_update_base_checked_for_undefined_refs() {
    assert!(has_error(
        r#"
record R { x: u64 }
entity E {
    routes { go(r: R) => [] }
    m_data: R { in go(r) => { let u = undefined_var { x: 1 }; u } }
}
"#,
        "V8"
    ));
}

// Bug: Match arm pattern bindings not added to scope in check_entity_expr_refs.
// `y` bound by pattern must not trigger V8.
#[test]
fn match_arm_binding_in_scope() {
    no_errors(
        r#"
entity E {
    routes { go() => [] }
    m_x: u64 { in go() => { match m_x { 0 => 0, y => y + 1 } } }
}
"#,
    );
}

#[test]
fn match_arm_some_binding_in_scope() {
    no_errors(
        r#"
entity E {
    routes { go(opt: Option<u64>) => [] }
    m_x: u64 { in go(opt) => { match opt { some(v) => v, none => 0 } } }
}
"#,
    );
}

// Bug: check_empty_string_as_address panics on entity.routes[0] when routes is empty.
#[test]
fn empty_routes_no_panic() {
    let src = "entity E { m_addr: address { in nonexistent() => msg::sender } }";
    let prog = parse(src);
    let _ = validate(&prog);
}

// Bug: For-loop pattern not added to route_params in check_pure_route_expr.
// `m_x` from for-loop should shadow the member, not trigger V11.
#[test]
fn for_loop_var_in_pure_route_shadows_member() {
    no_errors(
        r#"
entity E {
    routes {
        pure calc(items: Vec<u64>) -> Vec<u64> => [
            let result = { for m_x in items { m_x + 1 } };
            return(result)
        ]
    }
    m_x: u64 {}
}
"#,
    );
}

// Bug: Match arm bindings not added to scope in check_pure_route_expr.
// `m_x` from match pattern should shadow the member, not trigger V11.
#[test]
fn match_arm_binding_shadows_member_in_pure_route() {
    no_errors(
        r#"
entity E {
    routes {
        pure calc(x: u64) -> u64 => [
            let result = match x { 0 => 0, m_x => m_x + 1 };
            return(result)
        ]
    }
    m_x: u64 {}
}
"#,
    );
}

// Bug: CallRoute target route never validated for existence.
#[test]
fn call_nonexistent_route_is_error() {
    assert!(has_error(
        r#"
entity E {
    routes {
        go() => [call nonexistent()]
    }
    m_x: u64 { in go() => 0 }
}
"#,
        "V8"
    ));
}

#[test]
fn call_existing_route_is_ok() {
    no_errors(
        r#"
entity E {
    routes {
        go() => [call helper()]
        private helper() => []
    }
    m_x: u64 { in helper() => 0 }
}
"#,
    );
}

// Bug: Deploy entity name never validated against known entities.
#[test]
fn deploy_unknown_entity_is_warning() {
    assert!(has_warning(
        r#"
entity Factory {
    routes {
        create() => [deploy Nonexistent with { value: 1000000 }]
    }
    m_x: u64 {}
}
"#,
        "W5"
    ));
}

#[test]
fn deploy_known_entity_no_warning() {
    assert!(!has_warning(
        r#"
entity Vault {
    routes { go() => [] }
    m_x: u64 { in go() => 0 }
}
entity Factory {
    routes {
        create() => [deploy Vault with { value: 1000000 }]
    }
    m_x: u64 {}
}
"#,
        "W5"
    ));
}

// ===================================================================
// V12: init route constraints
// ===================================================================

#[test]
fn two_init_routes_is_error() {
    assert!(has_error(
        "entity E { routes { init a() => [] init b() => [] } m_x: u64 {} }",
        "V71",
    ));
}

#[test]
fn constructor_and_init_route_is_v66_error() {
    assert!(has_error(
        "entity E { routes { constructor() => [] init go() => [] } m_x: u64 { in constructor() => 0 } }",
        "V71",
    ));
}

#[test]
fn single_init_route_no_error() {
    no_errors("entity E { routes { init go() => [] } m_x: u64 { in go() => 0 } }");
}

// ===================================================================
// V72 / V74: platform throw reservation + platform:: expects
// ===================================================================

#[test]
fn expect_throw_platform_code_is_v72() {
    assert!(has_error(
        r#"
        entity E {
            routes { init create() => [] go() => [] }
            m_x: u64 { in create() => 0 }
        }
        test "bad" for E {
            call go()
            expect throw 90001
        }
        "#,
        "V72",
    ));
}

#[test]
fn expect_throw_unknown_platform_is_v74() {
    assert!(has_error(
        r#"
        entity E {
            routes { init create() => [] go() => [] }
            m_x: u64 { in create() => 0 }
        }
        test "bad" for E {
            call go()
            expect throw platform::NotARealPlatformThrow
        }
        "#,
        "V74",
    ));
}

#[test]
fn expect_throw_platform_factory_unauthorized_ok() {
    no_errors(
        r#"
        entity E {
            routes { init create() => [] go() => [] }
            m_x: u64 { in create() => 0 }
        }
        test "ok" for E {
            call go()
            expect throw platform::FactoryUnauthorized
        }
        "#,
    );
}

#[test]
fn deploy_peer_then_call_constructor_is_v73() {
    assert!(has_error(
        r#"
        entity Peer {
            routes { #[factory_only] constructor(x: u64) => [] }
            m_x: u64 { in constructor(x) => x }
        }
        entity Host {
            routes { go() => [] }
            m_y: u64 { in go() => 0 }
        }
        test "dup init" for Host {
            deploy p = Peer(1)
            call p.constructor(1)
        }
        "#,
        "V73",
    ));
}

#[test]
fn deploy_peer_without_followup_ctor_ok() {
    no_errors(
        r#"
        entity Peer {
            routes { #[factory_only] constructor(x: u64) => [] }
            m_x: u64 { in constructor(x) => x }
        }
        entity Host {
            routes { go() => [] view read() -> u64 => [ return(m_y) ] }
            m_y: u64 { in go() => 0 }
        }
        test "ok" for Host {
            deploy p = Peer(1)
            call go()
        }
        "#,
    );
}

// ===================================================================
// V42: return(value) requires a declared return type
// ===================================================================

#[test]
fn return_value_without_return_type_is_error() {
    assert!(has_error(
        "entity E { routes { init create() => [] a(n: u8) => [ return(m_x) ] } m_x: u64 { in create() => 0 } }",
        "V42",
    ));
}

#[test]
fn return_value_with_return_type_ok() {
    no_errors(
        "entity E { routes { init create() => [] a(n: u8) -> u64 => [ return(m_x) ] } m_x: u64 { in create() => 0 } }",
    );
}

#[test]
fn bare_return_without_return_type_ok() {
    // A bare `return` / `return()` is a valid early exit and does not
    // require a declared return type.
    no_errors(
        "entity E { routes { init create() => [] early() => [ return() ] } m_x: u64 { in create() => 0 } }",
    );
}

// ===================================================================
// V45: Multiple deploy of the same entity in one route
// ===================================================================

#[test]
fn double_deploy_different_args_is_warning() {
    assert!(has_warning(
        r#"
        entity Vault {
            identity m_id: u64
            routes { constructor() => [] }
            m_x: u64 { in constructor() => 0 }
        }
        entity Deployer {
            routes {
                constructor() => []
                spawn(a: u64, b: u64) => [
                    deploy Vault(a)
                    deploy Vault(b)
                ]
            }
            m_n: u64 { in constructor() => 0 in spawn(_, _) => m_n + 1 }
        }
        "#,
        "V45",
    ));
    assert!(!has_error(
        r#"
        entity Vault {
            identity m_id: u64
            routes { constructor() => [] }
            m_x: u64 { in constructor() => 0 }
        }
        entity Deployer {
            routes {
                constructor() => []
                spawn(a: u64, b: u64) => [
                    deploy Vault(a)
                    deploy Vault(b)
                ]
            }
            m_n: u64 { in constructor() => 0 in spawn(_, _) => m_n + 1 }
        }
        "#,
        "V45",
    ));
}

#[test]
fn double_deploy_identical_args_is_error() {
    assert!(has_error(
        r#"
        entity Vault {
            identity m_id: u64
            routes { constructor() => [] }
            m_x: u64 { in constructor() => 0 }
        }
        entity Deployer {
            routes {
                constructor() => []
                spawn(a: u64) => [
                    deploy Vault(a)
                    deploy Vault(a)
                ]
            }
            m_n: u64 { in constructor() => 0 in spawn(_) => m_n + 1 }
        }
        "#,
        "V45",
    ));
}

#[test]
fn double_deploy_const_fold_equal_args_is_error() {
    assert!(has_error(
        r#"
        entity Vault {
            identity m_id: u64
            routes { constructor() => [] }
            m_x: u64 { in constructor() => 0 }
        }
        entity Deployer {
            routes {
                constructor() => []
                spawn() => [
                    deploy Vault(0)
                    deploy Vault(0 + 0)
                ]
            }
            m_n: u64 { in constructor() => 0 in spawn() => m_n + 1 }
        }
        "#,
        "V45",
    ));
}

#[test]
fn double_deploy_wide_u256_max_equal_is_error() {
    assert!(has_error(
        r#"
        entity Vault {
            identity m_id: U256
            routes { constructor() => [] }
            m_x: U256 { in constructor() => 0 }
        }
        entity Deployer {
            routes {
                constructor() => []
                spawn() => [
                    deploy Vault(115792089237316195423570985008687907853269984665640564039457584007913129639935)
                    deploy Vault(0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF)
                ]
            }
            m_n: u64 { in constructor() => 0 in spawn() => m_n + 1 }
        }
        "#,
        "V45",
    ));
}

#[test]
fn funded_deploy_is_not_v45() {
    let src = r#"
        entity Vault {
            routes { constructor() => [] }
            m_x: u64 { in constructor() => 0 }
        }
        entity E {
            routes {
                constructor() => []
                go() => [ deploy Vault() with { value: 1 } ]
            }
            m_n: u64 { in constructor() => 0 in go() => m_n + 1 }
        }
    "#;
    assert!(!has_error(src, "V45"));
    assert!(!has_warning(src, "V45"));
}

const V45_CHILD: &str = r#"
    entity Child {
        identity m_id: u64
        identity m_salt: u64
        routes { constructor() => [] }
        m_x: u64 { in constructor() => 0 }
    }
"#;

fn v45_diags(routes: &str) -> (bool, bool) {
    let src = format!(
        "{V45_CHILD} entity P {{ routes {{ constructor() => [] {routes} }} m_n: u64 {{ in constructor() => 0 }} }}"
    );
    (has_error(&src, "V45"), has_warning(&src, "V45"))
}

#[test]
fn v45_compares_identity_values_not_argument_text() {
    // Same identity tuple: same CREATE2 address, the second deploy always reverts.
    assert_eq!(v45_diags("go() => [ deploy Child(7, 1) deploy Child(7, 1) ]"), (true, false));
    // A captured value keeps its identity across the two deploys.
    assert_eq!(
        v45_diags("go(a: u64) => [ let k = a + 1; deploy Child(k, 1) deploy Child(k, 1) ]"),
        (true, false)
    );
    // Different literals: distinct addresses, but kept as a reminder.
    assert_eq!(v45_diags("go() => [ deploy Child(7, 1) deploy Child(7, 2) ]"), (false, true));
}

#[test]
fn v45_exclusive_branches_do_not_collide() {
    assert_eq!(
        v45_diags("go(c: bool) => [ if c => [ deploy Child(7, 1) ] else [ deploy Child(7, 1) ] ]"),
        (false, false)
    );
}

#[test]
fn v45_deploy_in_a_loop_warns() {
    assert_eq!(v45_diags("go(xs: Vec<u64>) => [ for x in xs => [ deploy Child(x, 1) ] ]"), (false, true));
}

#[test]
fn v45_singleton_deployed_twice_is_an_error() {
    let src = r#"
        entity Single {
            routes { constructor() => [] }
            m_x: u64 { in constructor() => 0 }
        }
        entity P {
            routes { constructor() => [] go() => [ deploy Single() deploy Single() ] }
            m_n: u64 { in constructor() => 0 }
        }
    "#;
    assert!(has_error(src, "V45"));
}

// ===================================================================
// V76: `.push` placement / V77: duplicate members
// ===================================================================

fn push_entity(transforms: &str, routes: &str) -> String {
    format!(
        "entity A {{ routes {{ add(x: u64) => [] other(x: u64) => [] {routes} }} m_v: Vec<u64> {{ {transforms} }} m_w: Vec<u64> {{}} }}"
    )
}

#[test]
fn v76_push_is_accepted_as_the_tail_of_its_own_vec_transform() {
    assert!(!has_error(&push_entity("in add(x) => m_v.push(x)", ""), "V76"));
    assert!(!has_error(&push_entity("in add(x) => { let y = x + 1; m_v.push(y) }", ""), "V76"));
    let aliased = "type Items = Vec<u64> entity A { routes { add(x: u64) => [] } m_v: Items { in add(x) => m_v.push(x) } }";
    assert!(!has_error(aliased, "V76"));
}

#[test]
fn v76_push_outside_its_own_transform_tail_is_rejected() {
    for transform in [
        "in add(x) => { let y = m_v.push(x); y }",
        "in add(x) => m_w.push(x)",
        "in add(m_v) => m_v.push(1)",
        "in add(x) => { if x > 0 { m_v.push(x) } else { m_v } }",
    ] {
        assert!(has_error(&push_entity(transform, ""), "V76"), "{transform}");
    }
    let pure_fn = "pure fn f(v: Vec<u64>) -> Vec<u64> { v.push(1) } entity A { routes { go() => [] } }";
    assert!(has_error(pure_fn, "V76"));
}

#[test]
fn v77_duplicate_members_are_rejected_whatever_their_type() {
    for second in ["m: u8 {}", "m: u128 {}", "identity m: u8"] {
        let src = format!("entity A {{ routes {{ step() => [] }} m: u8 {{}} {second} }}");
        let dups: Vec<_> = validate(&parse(&src)).into_iter().filter(|d| d.code == "V77").collect();
        assert_eq!(dups.len(), 1, "{src}");
        assert_eq!(dups[0].message, "duplicate member 'm' in entity 'A'");
    }
}

#[test]
fn v77_reports_each_extra_declaration_per_entity() {
    let src = "entity A { routes { step() => [] } m: u8 {} m: u8 {} m: u8 {} } entity B { routes { step() => [] } m: u8 {} }";
    let dups: Vec<_> = validate(&parse(src)).into_iter().filter(|d| d.code == "V77").collect();
    assert_eq!(dups.len(), 2);
    assert!(dups.iter().all(|d| d.message.ends_with("entity 'A'")));
}

#[test]
fn v80_one_transform_per_member_and_route() {
    let src = "entity A { routes { go(x: u64) => [] step() => [] } m: u64 { in go(x) => x in go(x) => m + x in step() => 0 } }";
    let errs: Vec<_> = validate(&parse(src)).into_iter().filter(|d| d.code == "V80").collect();
    assert_eq!(errs.len(), 1, "{errs:?}");
    assert_eq!(
        errs[0].message,
        "member 'm' of entity 'A' has more than one transform for route 'go'; merge them into one expression"
    );
    let phased = "entity A { routes { go() => [ p1: [] p2: [] ] } m: u64 { in go() => p1: 1 p2: m + 1 } }";
    assert!(!has_error(phased, "V80"));
}

// ===================================================================
// E17 / L15: an empty map only in the constructor's transform
// ===================================================================

fn map_entity(transform: &str) -> String {
    format!(
        "entity A {{ routes {{ init constructor(k: u64) => [] go(k: u64, v: u64) => [] }} \
         m: HashMap<u64, u64> {{ in constructor(k) => {{}}.insert(k, 1) {transform} }} }}"
    )
}

fn target_errors(src: &str, target: Target) -> Vec<&'static str> {
    check_target_compat(&parse(src), target, true)
        .into_iter()
        .filter(|d| d.severity == Severity::Error)
        .map(|d| d.code)
        .collect()
}

#[test]
fn map_reset_outside_the_constructor_is_rejected_on_evm_and_lean() {
    for transform in [
        "in go(k, v) => {}.insert(k, v)",
        "in go(k, v) => {}",
        "in go(k, v) => HashMap::new()",
        "in go(k, v) => { if v > 0 { {}.insert(k, v) } else { m } }",
    ] {
        let src = map_entity(transform);
        assert!(target_errors(&src, Target::Evm).contains(&"E17"), "{transform}");
        assert!(target_errors(&src, Target::Lean).contains(&"L15"), "{transform}");
    }
}

#[test]
fn map_updates_and_constructor_initialisation_are_accepted() {
    let src = map_entity("in go(k, v) => m.insert(k, v).update(k, v)");
    assert!(!target_errors(&src, Target::Evm).contains(&"E17"));
    assert!(!target_errors(&src, Target::Lean).contains(&"L15"));
}

#[test]
fn map_operations_before_the_last_block_expression_are_refused() {
    // Only synthesized ASTs carry multi-expression blocks.
    use cambrian_transpiler::ast::{Expr, ExprKind};
    let mut program = parse(&map_entity("in go(k, v) => m.insert(k, v)"));
    let transform = &mut program.entities[0].members[0].transforms[1];
    let insert = transform.body.clone();
    let remove = Expr::new(ExprKind::MethodCall(
        Box::new(Expr::new(ExprKind::Ident("m".into()))),
        "remove".into(),
        vec![Expr::new(ExprKind::Ident("v".into()))],
    ));
    transform.body = Expr::new(ExprKind::Block(vec![insert, remove]));
    for (target, code) in [(Target::Evm, "E17"), (Target::Lean, "L15")] {
        let codes: Vec<_> = check_target_compat(&program, target, true).into_iter().map(|d| d.code).collect();
        assert!(codes.contains(&code), "{codes:?}");
    }
}

#[test]
fn map_operations_must_act_on_the_transformed_member() {
    let src = |body: &str| {
        format!(
            "entity A {{ routes {{ go(k: u64, v: u64) => [] }} \
             m: HashMap<u64, HashMap<u64, u64>> {{ in go(k, v) => {body} }} \
             n: HashMap<u64, HashMap<u64, u64>> {{}} }}"
        )
    };
    for body in [
        "n.insert(k, {})",
        "{ let x = n; x.remove(k) }",
        "n[k].insert(k, v)",
        "m[k].insert(k, v)",
        "{ let x = m[k]; x.remove(k) }",
    ] {
        assert!(target_errors(&src(body), Target::Evm).contains(&"E17"), "{body}");
        assert!(target_errors(&src(body), Target::Lean).contains(&"L15"), "{body}");
    }
    // Lean writes these by value; a Solidity mapping can be neither copied
    // nor cleared, and the EVM printer binds `let`s one name at a time.
    for body in [
        "m.update(k, m[v].update(k, v))",
        "m.update(k, {}.insert(k, v))",
        "m.update(k, m[v])",
        "{ let (a, b) = (k, v); m.update(a, m[a].insert(b, b)) }",
    ] {
        assert!(target_errors(&src(body), Target::Evm).contains(&"E17"), "{body}");
        assert!(!target_errors(&src(body), Target::Lean).contains(&"L15"), "{body}");
    }
    for body in [
        "m.update(k, m[k].update(k, v))",
        "{ let x = m; x.remove(k) }",
        "{ let inner = m[k]; m.update(k, inner.insert(k, v)) }",
        "{ if v > 0 { m.remove(k) } else { m } }",
    ] {
        assert!(!target_errors(&src(body), Target::Evm).contains(&"E17"), "{body}");
        assert!(!target_errors(&src(body), Target::Lean).contains(&"L15"), "{body}");
    }
}

// ===================================================================
// T38: implicit `result` only inside `expect <bool>`
// ===================================================================

const T38_ENTITY: &str = "entity A { routes { f() -> u64 => [ return(1) ] g(x: u64) => [] } }";

#[test]
fn t38_result_outside_expect_bool_is_rejected() {
    for body in ["call f()\n let r = result\n expect r == 1", "call f()\n call g(result + 1)"] {
        let src = format!("{T38_ENTITY} test \"t\" for A {{ {body} }}");
        assert!(has_error(&src, "T38"), "{body}");
    }
}

#[test]
fn t38_result_inside_expect_bool_or_as_a_declared_name_is_accepted() {
    for body in [
        "call f()\n expect result == 1",
        "let result = 5\n call g(result)",
    ] {
        let src = format!("{T38_ENTITY} test \"t\" for A {{ {body} }}");
        assert!(!has_error(&src, "T38"), "{body}");
    }
}

// ===================================================================
// V51: Unused `let` bindings
// ===================================================================

#[test]
fn unused_let_in_route_body_is_error() {
    assert!(has_error(
        r#"
        entity E {
            routes {
                constructor() => []
                go() => [
                    let x = 1;
                ]
            }
            m_n: u64 { in constructor() => 0 in go() => m_n }
        }
        "#,
        "V51",
    ));
}

#[test]
fn used_let_in_route_body_ok() {
    assert!(!has_error(
        r#"
        entity E {
            routes {
                constructor() => []
                go() -> u64 => [
                    let x = 1;
                    return(x)
                ]
            }
            m_n: u64 { in constructor() => 0 in go() => m_n }
        }
        "#,
        "V51",
    ));
}

#[test]
fn let_used_in_later_phase_is_not_unused() {
    // Cross-phase lets are hoisted to function scope by codegen; a binding
    // read by a later phase's actions is used (the ERC-4626 deposit shape).
    assert!(!has_error(
        r#"
        entity E {
            routes {
                constructor() => []
                go(amount: u64) -> u64 => [
                    read: [
                        let issued = amount + m_n;
                    ]
                    issue: [
                        return(issued)
                    ]
                ]
            }
            m_n: u64 { in constructor() => 0 in go(_) => m_n }
        }
        "#,
        "V51",
    ));
}

#[test]
fn let_used_in_later_phase_where_is_not_unused() {
    // A later phase's `where` clause is a usage site (V28 direction).
    assert!(!has_error(
        r#"
        entity E {
            routes {
                constructor() => []
                go(amount: u64) => [
                    read: [
                        let limit = m_n + 1;
                    ]
                    commit where (amount < limit) : throw 9 : [
                        ~> msg::sender
                    ]
                ]
            }
            m_n: u64 { in constructor() => 0 in go(_) => m_n }
        }
        "#,
        "V51",
    ));
}

#[test]
fn unused_let_in_phased_route_is_error() {
    // The cross-phase widening must not swallow genuinely dead bindings.
    assert!(has_error(
        r#"
        entity E {
            routes {
                constructor() => []
                go(amount: u64) -> u64 => [
                    read: [
                        let dead = amount + m_n;
                    ]
                    issue: [
                        return(amount)
                    ]
                ]
            }
            m_n: u64 { in constructor() => 0 in go(_) => m_n }
        }
        "#,
        "V51",
    ));
}

#[test]
fn unused_let_in_if_branch_is_error() {
    assert!(has_error(
        r#"
        entity E {
            routes {
                constructor() => []
                go(flag: bool) => [
                    if flag => [
                        let capped = std::math::clamp(m_n, 0, 10);
                    ]
                ]
            }
            m_n: u64 { in constructor() => 0 in go(_) => m_n }
        }
        "#,
        "V51",
    ));
}

// ===================================================================
// V52: Recursive / cyclic records
// ===================================================================

#[test]
fn recursive_record_is_error() {
    assert!(has_error(
        r#"
        record Node {
            v: u64,
            next: Node
        }
        entity E {
            routes { constructor() => [] }
            m_n: Node { }
        }
        "#,
        "V52",
    ));
}

#[test]
fn option_wrapped_recursive_record_ok() {
    assert!(!has_error(
        r#"
        record Node {
            v: u64,
            next: Option<Node>
        }
        entity E {
            routes { constructor() => [] }
            m_n: Option<Node> { in constructor() => none }
        }
        "#,
        "V52",
    ));
}

#[test]
fn mutual_recursive_records_are_error() {
    assert!(has_error(
        r#"
        record A { b: B }
        record B { a: A }
        entity E {
            routes { constructor() => [] }
            m_a: A { }
        }
        "#,
        "V52",
    ));
}

#[test]
fn cyclic_alias_pair_is_error() {
    assert!(has_error(
        r#"
        type A = B
        type B = A
        entity E {
            routes { constructor() => [] }
            m_x: u64 { in constructor() => 0 }
        }
        "#,
        "V52",
    ));
}

#[test]
fn self_alias_is_error() {
    assert!(has_error(
        r#"
        type A = A
        entity E {
            routes { constructor() => [] }
            m_x: u64 { in constructor() => 0 }
        }
        "#,
        "V52",
    ));
}

#[test]
fn option_wrapped_cyclic_alias_is_error() {
    assert!(has_error(
        r#"
        type A = Option<A>
        entity E {
            routes { constructor() => [] }
            m_x: u64 { in constructor() => 0 }
        }
        "#,
        "V52",
    ));
}

#[test]
fn alias_to_cyclic_record_is_error() {
    assert!(has_error(
        r#"
        type A = Node
        record Node { next: A }
        entity E {
            routes { constructor() => [] }
            m_n: Node { }
        }
        "#,
        "V52",
    ));
}

// ===================================================================
// V53: Nested pattern under `let some(...)`
// ===================================================================

#[test]
fn let_some_nested_pattern_is_error() {
    assert!(has_error(
        r#"
        entity E {
            routes {
                constructor() => []
                go(x: Option<u64>) => [
                    let some(none) = x;
                ]
            }
            m_n: u64 { in constructor() => 0 in go(_) => m_n }
        }
        "#,
        "V53",
    ));
}

#[test]
fn let_some_plain_ident_ok() {
    assert!(!has_error(
        r#"
        entity E {
            routes {
                constructor() => []
                go(x: Option<u64>) -> u64 => [
                    let some(v) = x;
                    return(v)
                ]
            }
            m_n: u64 { in constructor() => 0 }
        }
        "#,
        "V53",
    ));
}

// ===================================================================
// V46: retired (TYPED-LIT-0) — no implicit-address lint
// ===================================================================

#[test]
fn v46_retired_untyped_address_shaped_hex_no_warning() {
    assert!(!has_warning(
        r#"
        entity E {
            routes {
                constructor() => []
                go() -> u64 => [
                    let h = 0x1111111111111111111111111111111111111111;
                    return(h as u64)
                ]
            }
            m_n: u64 { in constructor() => 0 in go() => m_n }
        }
        "#,
        "V46",
    ));
}

#[test]
fn v46_retired_explicit_cast_still_ok() {
    assert!(!has_warning(
        r#"
        entity E {
            routes {
                constructor() => []
                go() -> address => [
                    let h = 0x1111111111111111111111111111111111111111 as address;
                    return(h)
                ]
            }
            m_n: u64 { in constructor() => 0 in go() => m_n }
        }
        "#,
        "V46",
    ));
}

// ===================================================================
// V47: Unreachable / overlapping match arms
// ===================================================================

#[test]
fn match_arm_after_wildcard_is_warning() {
    assert!(has_warning(
        r#"
        entity E {
            routes {
                constructor() => []
                go(x: u64) => []
            }
            m_n: u64 {
                in constructor() => 0
                in go(x) => {
                    match x { _ => 0, 1 => 1 }
                }
            }
        }
        "#,
        "V47",
    ));
}

#[test]
fn match_duplicate_int_literal_is_warning() {
    assert!(has_warning(
        r#"
        entity E {
            routes {
                constructor() => []
                go(x: u64) => []
            }
            m_n: u64 {
                in constructor() => 0
                in go(x) => {
                    match x { 1 => 1, 1 => 2, _ => 0 }
                }
            }
        }
        "#,
        "V47",
    ));
}

const M4_TAG_MATCH: &str = r#"
    enum Tag { A, B }
    entity E {
        routes {
            constructor() => []
            go(t: Tag) => []
        }
        m_n: u64 {
            in constructor() => 0
            in go(t) => {
                ARMS
            }
        }
    }
"#;

#[test]
fn bare_variant_arms_are_variants_not_catch_alls() {
    let src = M4_TAG_MATCH.replace("ARMS", "match t { A => 1, B => 2 }");
    assert!(!has_warning(&src, "V47"), "`A` names a variant of `t: Tag`, so `B` is reachable");
    assert!(!has_error(&src, "V66"), "`A` + `B` cover `Tag`");
}

#[test]
fn bare_variant_arm_alone_is_non_exhaustive_v66() {
    let src = M4_TAG_MATCH.replace("ARMS", "match t { A => 1 }");
    assert!(has_error(&src, "V66"));
}

#[test]
fn bare_variant_arm_duplicates_qualified_arm_v47() {
    let src = M4_TAG_MATCH.replace("ARMS", "match t { Tag::A => 1, A => 2, B => 3 }");
    assert!(has_warning(&src, "V47"));
}

#[test]
fn bare_non_variant_arm_is_a_catch_all_binder_v47() {
    let src = M4_TAG_MATCH.replace("ARMS", "match t { other => 1, B => 2 }");
    assert!(has_warning(&src, "V47"));
}

// ===================================================================
// V48: if-without-else in value contexts
// ===================================================================

#[test]
fn if_without_else_in_transform_is_error() {
    assert!(has_error(
        r#"
        entity E {
            routes {
                constructor() => []
                pick(on: bool) => []
            }
            m_flag: bool {
                in constructor() => false
                in pick(on) => {
                    if on { true }
                }
            }
        }
        "#,
        "V48",
    ));
}

#[test]
fn statement_if_without_else_ok() {
    assert!(!has_error(
        r#"
        entity E {
            routes {
                constructor() => []
                go(c: bool) => [
                    if c => [ throw 1 ]
                ]
            }
            m_n: u64 { in constructor() => 0 in go(_) => m_n }
        }
        "#,
        "V48",
    ));
}

#[test]
fn if_with_else_in_transform_ok() {
    assert!(!has_error(
        r#"
        entity E {
            routes {
                constructor() => []
                pick(on: bool) => []
            }
            m_flag: bool {
                in constructor() => false
                in pick(on) => {
                    if on { true } else { false }
                }
            }
        }
        "#,
        "V48",
    ));
}

// ===================================================================
// V13: duplicate phase names
// ===================================================================

#[test]
fn duplicate_phase_names_is_error() {
    assert!(has_error(
        "entity E { routes { go() => [a: [] a: []] } m_x: u64 { in go() => a: 1 } }",
        "V13",
    ));
}

#[test]
fn unique_phase_names_no_error() {
    no_errors("entity E { routes { go() => [a: [] b: []] } m_x: u64 { in go() => a: 1 b: 2 } }");
}

// ===================================================================
// V14: phased/unphased mismatch
// ===================================================================

#[test]
fn phased_route_with_unphased_member_is_error() {
    assert!(has_error(
        "entity E { routes { go() => [a: []] } m_x: u64 { in go() => 1 } }",
        "V14",
    ));
}

// ===================================================================
// V15: unknown phase tag
// ===================================================================

#[test]
fn unknown_phase_tag_is_error() {
    assert!(has_error(
        "entity E { routes { go() => [a: [] b: []] } m_x: u64 { in go() => c: 1 } }",
        "V15",
    ));
}

// ===================================================================
// V20: empty string as address
// ===================================================================

#[test]
fn empty_string_compared_to_address_member_is_error() {
    assert!(has_error(
        r#"entity E { routes { go() => [] } m_addr: address { in go() => { if m_addr == "" { m_addr } else { msg::sender } } } }"#,
        "V20",
    ));
}

// ===================================================================
// V21/V22: namespace imports
// ===================================================================

#[test]
fn unknown_namespace_import_is_error() {
    assert!(has_error(
        "use unknown\nentity E { routes { go() => [] } m_x: u64 {} }",
        "V21",
    ));
}

#[test]
fn namespace_without_import_is_error() {
    assert!(has_error(
        "entity E { routes { go() => [gosh::rawReserve(100, 0)] } m_x: u64 {} }",
        "V22",
    ));
}

// ===================================================================
// Purity: sys:: ref in pure fn is V4 error
// ===================================================================

#[test]
fn sys_ref_in_pure_fn_is_error() {
    assert!(has_error(
        "pure fn f() -> u64 { sys::now }\nentity E { routes { go() => [] } m_x: u64 {} }",
        "V4",
    ));
}

// ===================================================================
// Temporal reference chain: 3 members
// ===================================================================

#[test]
fn temporal_chain_three_members_valid() {
    no_errors(
        "entity E { routes { go() => [] } m_a: u64 { in go() => 0 } m_b: u64 { in go() => ^m_a + 1 } m_c: u64 { in go() => ^m_b + 1 } }",
    );
}

// ===================================================================
// Const expression validation: valid constant used in transform
// ===================================================================

#[test]
fn const_expression_used_in_transform_valid() {
    no_errors(
        "entity E { const MAX_VAL: u64 = 100 routes { go() => [] } m_x: u64 { in go() => MAX_VAL } }",
    );
}

// ===================================================================
// T9: registry references unknown entity
// ===================================================================

#[test]
fn registry_unknown_entity_is_warning() {
    assert!(has_warning(
        r#"
        entity Vault {
            identity m_id: u64
            routes { constructor() => [] }
            m_x: u64 { in constructor() => 0 }
        }
        test "t" for Vault with { m_id: 1 } {
            registry UnknownEntity { code_hash: 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, code_depth: 1, wasm_hash: 0xbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb }
            call constructor()
            expect state { m_x: 0 }
        }
    "#,
        "T9"
    ));
}

#[test]
fn registry_known_entity_no_warning() {
    let ws = warnings(
        r#"
        entity Vault {
            identity m_id: u64
            routes { constructor() => [] }
            m_x: u64 { in constructor() => 0 }
        }
        test "t" for Vault with { m_id: 1 } {
            registry Vault { code_hash: 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, code_depth: 1, wasm_hash: 0xbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb }
            call constructor()
            expect state { m_x: 0 }
        }
    "#,
    );
    assert!(
        !ws.contains(&"T9"),
        "known entity should not produce T9 warning: {:?}",
        ws
    );
}

// ===================================================================
// V16/V17: Identity member constraints — grammar prevents triggering
// these from source, so they are defense-in-depth only. Skipped.
// ===================================================================

// ===================================================================
// V23: Named send to untyped address
// ===================================================================

#[test]
fn v23_named_send_to_untyped_address() {
    assert!(has_error(
        r#"
entity Foo {
    routes { route1(n: u64) => [ping(n) ~> m_target] }
    m_target: address {}
}
"#,
        "V23"
    ));
}

// ===================================================================
// V25: gosh::updateCode wrong argument count
// ===================================================================

#[test]
fn v25_update_code_wrong_arity() {
    assert!(has_error(
        r#"
use gosh
entity Foo {
    routes {
        up() => [gosh::updateCode() with onUpgrade()]
        onUpgrade() => []
    }
    m_x: u64 { in onUpgrade() => 0 }
}
"#,
        "V25"
    ));
}

// ===================================================================
// W4: Duplicate use gosh
// ===================================================================

#[test]
fn w4_duplicate_use_gosh() {
    assert!(has_warning(
        r#"
use gosh
use gosh
entity Foo {
    routes { ping() => [] }
    m_x: u64 { in ping() => 0 }
}
"#,
        "W4"
    ));
}

// ===================================================================
// W6: Deprecated standalone gosh::setcode
// ===================================================================

// ===================================================================
// W9: Nested record / enum / type alias duplicates program-scope name
// ===================================================================

#[test]
fn w9_nested_record_duplicates_program_scope() {
    assert!(has_warning(
        r#"
record Packet { v: u64 }
entity Holder {
    record Packet { v: u64 }
    routes { constructor() => [] }
    m_p: HashMap<u64, Packet> { in constructor() => {} }
}
"#,
        "W9"
    ));
}

#[test]
fn w9_nested_enum_duplicates_program_scope() {
    assert!(has_warning(
        r#"
enum Status { On, Off }
entity Gate {
    enum Status { On, Off }
    routes { constructor() => [] }
    m_s: Status { in constructor() => Status::On }
}
"#,
        "W9"
    ));
}

#[test]
fn w9_nested_alias_duplicates_program_scope() {
    assert!(has_warning(
        r#"
type Amount = u64
entity Vault {
    type Amount = u64
    routes { constructor() => [] }
    m_n: Amount { in constructor() => 0 }
}
"#,
        "W9"
    ));
}

#[test]
fn w9_distinct_names_are_silent() {
    assert!(!has_warning(
        r#"
record Packet { v: u64 }
entity Holder {
    record Envelope { v: u64 }
    routes { constructor() => [] }
    m_p: HashMap<u64, Envelope> { in constructor() => {} }
}
"#,
        "W9"
    ));
}

#[test]
fn w6_deprecated_standalone_setcode() {
    assert!(has_warning(
        r#"
use gosh
entity Foo {
    routes {
        up(code: CamData) => [gosh::setcode(code)]
    }
    m_x: u64 {}
}
"#,
        "W6"
    ));
}

// ===================================================================
// T1: Test references nonexistent entity
// ===================================================================

#[test]
fn t1_entity_not_found_in_test() {
    assert!(has_error(
        r#"
entity Foo {
    routes { ping() => [] }
    m_x: u64 { in ping() => 0 }
}
test "bad" for NonExistent {
    call ping()
}
"#,
        "T1"
    ));
}

// ===================================================================
// T2: Test calls nonexistent route
// ===================================================================

#[test]
fn t2_route_not_found_in_test() {
    assert!(has_error(
        r#"
entity Foo {
    routes { ping() => [] }
    m_x: u64 { in ping() => 0 }
}
test "bad" for Foo {
    call nonexistent()
    expect state { m_x: 0 }
}
"#,
        "T2"
    ));
}

// ===================================================================
// T3: Test call with wrong number of arguments
// ===================================================================

#[test]
fn t3_wrong_arg_count_in_test() {
    assert!(has_error(
        r#"
entity Foo {
    routes { ping(n: u64) => [] }
    m_x: u64 { in ping(n) => n }
}
test "bad" for Foo {
    call ping()
    expect state { m_x: 0 }
}
"#,
        "T3"
    ));
}

// ===================================================================
// T4: Test expect references nonexistent member
// ===================================================================

#[test]
fn t4_unknown_field_in_expect() {
    assert!(has_error(
        r#"
entity Foo {
    routes { ping() => [] }
    m_x: u64 { in ping() => 0 }
}
test "bad" for Foo {
    call ping()
    expect state { m_nonexistent: 0 }
}
"#,
        "T4"
    ));
}

// ===================================================================
// T5: expect state before any call
// (Source: T5 = "expect before call", T6 = "no call at all")
// ===================================================================

#[test]
fn t5_expect_state_before_call() {
    assert!(has_error(
        r#"
entity Foo {
    routes { ping() => [] }
    m_x: u64 { in ping() => 0 }
}
test "bad" for Foo {
    expect state { m_x: 0 }
    call ping()
}
"#,
        "T5"
    ));
}

// ===================================================================
// T6: Test without any call (related to user's T5 request)
// ===================================================================

#[test]
fn t6_test_without_call() {
    assert!(has_error(
        r#"
entity Foo {
    routes { ping() => [] }
    m_x: u64 { in ping() => 0 }
}
test "bad" for Foo {
    expect state { m_x: 0 }
}
"#,
        "T6"
    ));
}

// ===================================================================
// T8: Unknown namespace in test set context (warning)
// ===================================================================

#[test]
fn t8_unknown_namespace_in_set_context() {
    assert!(has_warning(
        r#"
entity Foo {
    routes { ping() => [] }
    m_x: u64 { in ping() => 0 }
}
test "bad" for Foo {
    badns { some_field: 0 }
    call ping()
    expect state { m_x: 0 }
}
"#,
        "T8"
    ));
}

// ===================================================================
// VarCall validation
// ===================================================================

#[test]
fn var_call_valid_with_member_transform() {
    no_errors(
        r#"
entity Token {
    routes {
        constructor() => []
        view balanceOf(owner: address) -> U256 => [
            return(m_supply)
        ]
    }
    m_supply: U256 {
        in constructor() => 0
    }
}

entity Tracker {
    routes {
        constructor(token_addr: Address<Token>) => []
        refresh(who: address) => [
            fetch: [
                var bal = balanceOf(who) ~> m_token;
            ]
            apply: []
        ]
    }
    m_token: Address<Token> {
        in constructor(token_addr) => token_addr
    }
    m_cached: U256 {
        in constructor() => 0
        in refresh(who) => apply: bal
    }
}
"#,
    );
}

#[test]
fn var_call_v23_nonexistent_route() {
    assert!(
        has_error(
            r#"
entity Token {
    routes {
        constructor() => []
    }
}

entity Vault {
    routes {
        constructor(t: Address<Token>) => []
        query(who: address) => [
            var bal = nonExistent(who) ~> m_token;
        ]
    }
    m_token: Address<Token> {
        in constructor(t) => t
    }
}
"#,
            "V23"
        ),
        "var call to non-existent route should emit V23"
    );
}

#[test]
fn var_call_v24_void_route() {
    assert!(
        has_error(
            r#"
entity Token {
    routes {
        constructor() => []
        doSomething(x: U256) => []
    }
}

entity Vault {
    routes {
        constructor(t: Address<Token>) => []
        act(x: U256) => [
            var result = doSomething(x) ~> m_token;
        ]
    }
    m_token: Address<Token> {
        in constructor(t) => t
    }
}
"#,
            "V24"
        ),
        "var call to void route should emit V24"
    );
}

#[test]
fn var_call_v25_shadows_route_param() {
    assert!(
        has_error(
            r#"
entity Token {
    routes {
        constructor() => []
        view balanceOf(owner: address) -> U256 => [
            return(m_supply)
        ]
    }
    m_supply: U256 {
        in constructor() => 0
    }
}

entity Vault {
    routes {
        constructor(t: Address<Token>) => []
        query(bal: address) => [
            var bal = balanceOf(bal) ~> m_token;
        ]
    }
    m_token: Address<Token> {
        in constructor(t) => t
    }
}
"#,
            "V25"
        ),
        "var shadowing route param should emit V25"
    );
}

#[test]
fn var_call_v25_shadows_state_member() {
    assert!(
        has_error(
            r#"
entity Token {
    routes {
        constructor() => []
        view balanceOf(owner: address) -> U256 => [
            return(m_supply)
        ]
    }
    m_supply: U256 {
        in constructor() => 0
    }
}

entity Vault {
    routes {
        constructor(t: Address<Token>) => []
        query(who: address) => [
            var m_token = balanceOf(who) ~> m_token;
        ]
    }
    m_token: Address<Token> {
        in constructor(t) => t
    }
}
"#,
            "V25"
        ),
        "var shadowing state member should emit V25"
    );
}

#[test]
fn var_call_v25_duplicate_var_name() {
    assert!(
        has_error(
            r#"
entity Token {
    routes {
        constructor() => []
        view balanceOf(owner: address) -> U256 => [
            return(m_supply)
        ]
        view totalSupply() -> U256 => [
            return(m_supply)
        ]
    }
    m_supply: U256 {
        in constructor() => 0
    }
}

entity Vault {
    routes {
        constructor(t: Address<Token>) => []
        query(who: address) => [
            var x = balanceOf(who) ~> m_token;
            var x = totalSupply() ~> m_token;
        ]
    }
    m_token: Address<Token> {
        in constructor(t) => t
    }
}
"#,
            "V25"
        ),
        "duplicate var name in same route should emit V25"
    );
}

#[test]
fn var_call_v11_in_pure_route() {
    assert!(
        has_error(
            r#"
entity Token {
    routes {
        constructor() => []
        view balanceOf(owner: address) -> U256 => [
            return(m_supply)
        ]
    }
    m_supply: U256 {
        in constructor() => 0
    }
}

entity Vault {
    routes {
        constructor(t: Address<Token>) => []
        pure pureQuery(who: address) -> U256 => [
            var bal = balanceOf(who) ~> m_token;
            return(bal)
        ]
    }
    m_token: Address<Token> {
        in constructor(t) => t
    }
}
"#,
            "V11"
        ),
        "var call in pure route should emit V11"
    );
}

#[test]
fn var_call_v23_untyped_address() {
    assert!(
        has_error(
            r#"
entity Vault {
    routes {
        constructor() => []
        query(dest: address) => [
            var bal = balanceOf(dest) ~> dest;
        ]
    }
}
"#,
            "V23"
        ),
        "var call to untyped address should emit V23"
    );
}

#[test]
fn var_call_v26_unphased_route_with_var_in_transform() {
    assert!(
        has_error(
            r#"
entity Token {
    routes {
        constructor() => []
        view balanceOf(owner: address) -> U256 => [
            return(m_supply)
        ]
    }
    m_supply: U256 {
        in constructor() => 0
    }
}

entity Tracker {
    routes {
        constructor(token_addr: Address<Token>) => []
        refresh(who: address) => [
            var bal = balanceOf(who) ~> m_token;
        ]
    }
    m_token: Address<Token> {
        in constructor(token_addr) => token_addr
    }
    m_cached: U256 {
        in constructor() => 0
        in refresh(who) => bal
    }
}
"#,
            "V26"
        ),
        "var used in unphased member transform should emit V26"
    );
}

#[test]
fn var_call_v26_same_phase_var_in_transform() {
    assert!(
        has_error(
            r#"
entity Token {
    routes {
        constructor() => []
        view balanceOf(owner: address) -> U256 => [
            return(m_supply)
        ]
    }
    m_supply: U256 {
        in constructor() => 0
    }
}

entity Tracker {
    routes {
        constructor(token_addr: Address<Token>) => []
        refresh(who: address) => [
            fetch: [
                var bal = balanceOf(who) ~> m_token;
            ]
        ]
    }
    m_token: Address<Token> {
        in constructor(token_addr) => token_addr
    }
    m_cached: U256 {
        in constructor() => 0
        in refresh(who) => fetch: bal
    }
}
"#,
            "V26"
        ),
        "var used in same phase transform should emit V26"
    );
}

#[test]
fn var_call_v26_earlier_phase_var_in_transform_is_ok() {
    no_errors(
        r#"
entity Token {
    routes {
        constructor() => []
        view balanceOf(owner: address) -> U256 => [
            return(m_supply)
        ]
    }
    m_supply: U256 {
        in constructor() => 0
    }
}

entity Tracker {
    routes {
        constructor(token_addr: Address<Token>) => []
        refresh(who: address) => [
            fetch: [
                var bal = balanceOf(who) ~> m_token;
            ]
            update: []
        ]
    }
    m_token: Address<Token> {
        in constructor(token_addr) => token_addr
    }
    m_cached: U256 {
        in constructor() => 0
        in refresh(who) => update: bal
    }
}
"#,
    );
}

#[test]
fn var_call_v26_in_arithmetic_transform() {
    assert!(
        has_error(
            r#"
entity Token {
    routes {
        constructor() => []
        view totalSupply() -> U256 => [
            return(m_supply)
        ]
    }
    m_supply: U256 {
        in constructor() => 0
    }
}

entity Stats {
    routes {
        constructor(token_addr: Address<Token>) => []
        snapshot() => [
            var supply = totalSupply() ~> m_token;
        ]
    }
    m_token: Address<Token> {
        in constructor(token_addr) => token_addr
    }
    m_double: U256 {
        in constructor() => 0
        in snapshot() => supply * 2
    }
}
"#,
            "V26"
        ),
        "var used in arithmetic in unphased transform should emit V26"
    );
}

// ===================================================================
// Phases Q2A: per-phase where clause var-scoping diagnostics
// ===================================================================

/// Per-phase where on phase P0 may NOT reference a var defined in the same
/// phase P0. The var is not yet bound when the per-phase where is evaluated.
#[test]
fn phase_where_var_in_same_phase_emits_v28() {
    assert!(
        has_error(
            r#"
entity Token {
    routes {
        constructor() => []
        view balanceOf(o: address) -> U256 => [ return(m_s) ]
    }
    m_s: U256 { in constructor() => 0 }
}
entity V {
    routes {
        constructor(t: Address<Token>) => []
        go(who: address) => [
            fetch where bal > 0 : throw 1: [
                var bal = balanceOf(who) ~> m_t;
            ]
        ]
    }
    m_t: Address<Token> { in constructor(t) => t }
}
"#,
            "V28"
        ),
        "per-phase where referencing same-phase var should emit V28"
    );
}

/// Per-phase where on phase P0 may NOT reference a var defined in a LATER
/// phase. Phases run sequentially and earlier phases cannot see later vars.
#[test]
fn phase_where_var_in_later_phase_emits_v28() {
    assert!(
        has_error(
            r#"
entity Token {
    routes {
        constructor() => []
        view balanceOf(o: address) -> U256 => [ return(m_s) ]
    }
    m_s: U256 { in constructor() => 0 }
}
entity V {
    routes {
        constructor(t: Address<Token>) => []
        go(who: address) => [
            early where bal > 0 : throw 2: [
            ]
            late: [
                var bal = balanceOf(who) ~> m_t;
            ]
        ]
    }
    m_t: Address<Token> { in constructor(t) => t }
}
"#,
            "V28"
        ),
        "per-phase where referencing later-phase var should emit V28"
    );
}

/// Route-level where clauses are evaluated BEFORE any phase runs, so they
/// cannot reference vars (which only exist after their defining VarCall).
#[test]
fn route_where_referencing_var_emits_v27() {
    assert!(
        has_error(
            r#"
entity Token {
    routes {
        constructor() => []
        view balanceOf(o: address) -> U256 => [ return(m_s) ]
    }
    m_s: U256 { in constructor() => 0 }
}
entity V {
    routes {
        constructor(t: Address<Token>) => []
        go(who: address) where bal > 0 : throw 3 => [
            fetch: [
                var bal = balanceOf(who) ~> m_t;
            ]
        ]
    }
    m_t: Address<Token> { in constructor(t) => t }
}
"#,
            "V27"
        ),
        "route-level where referencing a var should emit V27"
    );
}

/// Positive control: per-phase where on a LATER phase referencing a var
/// from an EARLIER phase must validate cleanly (no V27/V28).
#[test]
fn phase_where_var_from_earlier_phase_is_ok() {
    let src = r#"
entity Token {
    routes {
        constructor() => []
        view balanceOf(o: address) -> U256 => [ return(m_s) ]
    }
    m_s: U256 { in constructor() => 0 }
}
entity V {
    routes {
        constructor(t: Address<Token>) => []
        go(who: address) => [
            fetch: [
                var bal = balanceOf(who) ~> m_t;
            ]
            act where bal > 0 : throw 4: [
            ]
        ]
    }
    m_t: Address<Token> { in constructor(t) => t }
}
"#;
    let errs = errors(src);
    assert!(
        !errs.contains(&"V27") && !errs.contains(&"V28"),
        "earlier-phase var should be visible in later per-phase where, got: {:?}",
        errs
    );
}

// ===========================================================================
// V29: action-level `for` loop body restrictions.
// ===========================================================================

#[test]
fn v29_action_for_var_call_in_body_rejected() {
    let src = r#"
entity B {
    routes {
        view ping(x: U256) -> U256 => [ return(x) ]
    }
}
entity A {
    routes {
        constructor(b: Address<B>) => []
        broadcast(targets: Vec<Address<B>>) => [
            for t in targets => [
                var r = ping(0) ~> t;
            ]
        ]
    }
    m_b: Address<B> { in constructor(b) => b }
}
"#;
    assert!(
        has_error(src, "V29"),
        "var call inside action-level for must be rejected with V29"
    );
}

#[test]
fn v29_action_for_return_in_body_rejected() {
    let src = r#"
entity A {
    routes {
        first(xs: Vec<U256>) -> U256 => [
            for x in xs => [
                return(x)
            ]
        ]
    }
}
"#;
    assert!(
        has_error(src, "V29"),
        "`return(...)` inside action-level for must be rejected with V29"
    );
}

#[test]
fn v29_action_for_pure_send_body_ok() {
    let src = r#"
entity A {
    routes {
        airdrop(amount: uint256, recipients: Vec<address>) => [
            for r in recipients => [
                ~> r with {value: amount}
            ]
        ]
    }
}
"#;
    let errs = errors(src);
    assert!(
        !errs.contains(&"V29"),
        "send-only body inside action-level for must validate cleanly, got: {:?}",
        errs
    );
}

#[test]
fn v29_action_for_nested_for_inherits_restriction() {
    let src = r#"
entity A {
    routes {
        nest(xs: Vec<U256>) -> U256 => [
            for x in xs => [
                for y in xs => [
                    return(y)
                ]
            ]
        ]
    }
}
"#;
    assert!(
        has_error(src, "V29"),
        "nested action-level for must inherit V29 restrictions"
    );
}

// ===========================================================================
// Phase EVM-2 K1/K2 (Cluster K) — silent-miscompile rejection (E15-E21)
// ===========================================================================
//
// These run against `check_evm_target_compat` (the EVM-target-specific
// pass), not the generic `validate()`. Helper below.

fn evm_compat_codes(src: &str) -> Vec<&'static str> {
    let prog = parse(src);
    cambrian_transpiler::validate::check_evm_target_compat(&prog)
        .into_iter()
        .filter(|d| d.severity == Severity::Error)
        .map(|d| d.code)
        .collect()
}

fn evm_compat_codes_det(src: &str) -> Vec<&'static str> {
    let prog = parse(src);
    cambrian_transpiler::validate::check_evm_target_compat_with(&prog, true)
        .into_iter()
        .filter(|d| d.severity == Severity::Error)
        .map(|d| d.code)
        .collect()
}

#[test]
fn evm2_e15_gosh_namespaced_call_in_expr_position_errors() {
    // `gosh::sha256(...)` in expression position previously lowered
    // to literal `0` (silent miscompile). E15 promotes that to a
    // hard error.
    let src = r#"
use gosh

entity X {
    routes {
        view get() -> u64 => [
            return(gosh::sha256(0))
        ]
    }
    m_dummy: u64 {}
}
"#;
    let codes = evm_compat_codes(src);
    assert!(
        codes.contains(&"E15"),
        "expected E15 for gosh:: in expr position, got {:?}",
        codes
    );
}

#[test]
fn evm2_e15_does_not_fire_for_evm_namespace() {
    // `evm::*` calls have a real lowering table (`gen_evm_ns`); E15
    // must only fire for `gosh::*`.
    let src = r#"
entity X {
    routes {
        view get() -> u64 => [
            return(evm::keccak256(0))
        ]
    }
    m_dummy: u64 {}
}
"#;
    let codes = evm_compat_codes(src);
    assert!(
        !codes.contains(&"E15"),
        "E15 must not fire for `evm::` namespace, got {:?}",
        codes
    );
}

#[test]
fn evm2_e26_rescue_recover_errors_on_evm_domain_only() {
    let src = r#"
entity Bouncer {
    routes {
        sendBounce(dest: Address<Bouncer>, value: u64) => [
            rescue bounce_failed: acceptValue(value) ~> dest
        ]
        acceptValue(value: u64) => []
        recover bounce_failed(body: CamData) => []
    }
    m_x: u64 {}
}
"#;
    let prog = parse(src);
    let evm = check_target_compat(&prog, Target::Evm, false);
    assert!(
        evm.iter().any(|d| d.code == "E26" && d.severity == Severity::Error),
        "E26 must reject rescue/recover on --target evm: {:?}",
        evm
    );
    let lean = check_target_compat(&prog, Target::Lean, false);
    assert!(
        lean.iter().any(|d| d.code == "E26" && d.severity == Severity::Error),
        "E26 must reject rescue/recover on --target lean: {:?}",
        lean
    );
    assert!(
        !lean.iter().any(|d| d.code == "L12"),
        "L12 is superseded by E26: {:?}",
        lean
    );
    let acki = check_target_compat(&prog, Target::AckiNacki, false);
    assert!(
        !acki.iter().any(|d| d.code == "E26"),
        "E26 must not fire on Acki Nacki: {:?}",
        acki
    );
    let native = check_target_compat(&prog, Target::Native, false);
    assert!(
        !native.iter().any(|d| d.code == "E26"),
        "E26 must not fire on Native (TVM-model testbed): {:?}",
        native
    );
}

#[test]
fn evm2_e16_address_of_outside_deterministic_mode_errors() {
    // `address_of E(args)` is only valid when `deterministic_addresses
    // = true`. Without it, the codegen returns None and we silently
    // emit `0`. E16 rejects the bare form.
    let src = r#"
entity Other {
    routes {
        view get() -> u64 => [ return(0) ]
    }
    m_id: u64 {}
}

entity X {
    routes {
        view who() -> address => [
            return(address_of Other(1))
        ]
    }
    m_dummy: u64 {}
}
"#;
    let codes = evm_compat_codes(src);
    assert!(
        codes.contains(&"E16"),
        "expected E16 for address_of in non-deterministic mode, got {:?}",
        codes
    );
}

#[test]
fn evm2_e16_address_of_in_deterministic_mode_ok() {
    let src = r#"
entity Other {
    routes {
        view get() -> u64 => [ return(0) ]
    }
    m_id: u64 {}
}

entity X {
    routes {
        view who() -> address => [
            return(address_of Other(1))
        ]
    }
    m_dummy: u64 {}
}
"#;
    let codes = evm_compat_codes_det(src);
    assert!(
        !codes.contains(&"E16"),
        "address_of must be accepted in deterministic mode, got {:?}",
        codes
    );
}

#[test]
fn evm2_e17_unrecognized_mapping_transform_shape_errors() {
    // A HashMap transform body that is neither insert/update/remove
    // (nor an if/block/let-wrapped variant) silently emits a no-op
    // comment. E17 catches that.
    let src = r#"
entity X {
    routes {
        push(k: address) => []
    }
    m_dummy: u64 {}
    m_map: HashMap<address, u64> {
        in push(k) => k as u64
    }
}
"#;
    let codes = evm_compat_codes(src);
    assert!(
        codes.contains(&"E17"),
        "expected E17 for unrecognised HashMap transform shape, got {:?}",
        codes
    );
}

#[test]
fn evm2_e17_recognised_insert_transform_ok() {
    let src = r#"
entity X {
    routes {
        push(k: address, v: u64) => []
    }
    m_dummy: u64 {}
    m_map: HashMap<address, u64> {
        in push(k, v) => m_map.insert(k, v)
    }
}
"#;
    let codes = evm_compat_codes(src);
    assert!(
        !codes.contains(&"E17"),
        "insert/update/remove must be accepted, got {:?}",
        codes
    );
}

/// Every diagnostic `--target evm` reports for `src` (validation plus the EVM
/// target rules, the checked IR included).
fn evm_all_codes(src: &str) -> Vec<String> {
    let program = parse(src);
    let mut diags = cambrian_transpiler::validate::validate(&program);
    diags.extend(cambrian_transpiler::validate::check_target_compat(&program, Target::Evm, true));
    diags.into_iter().filter(|d| d.severity == Severity::Error).map(|d| d.code.to_string()).collect()
}

#[test]
fn tuple_destructure_of_an_unknown_call_is_refused_by_the_checker() {
    // E23 (retired in P11b-6d) refused destructures whose slots the legacy
    // printer could not type. The checked IR types every slot or refuses the
    // route: here the call has no lowering (X01).
    let src = r#"
entity X {
    routes {
        #[factory_only]
        constructor() => []
        view run(a: U256) -> U256 => [
            let (q, r) = m_dummy.someUnknownCall(a);
            return(q + r)
        ]
    }
    m_dummy: U256 { in constructor() => 0 }
}
"#;
    let codes = evm_all_codes(src);
    assert!(codes.iter().any(|c| c == "X01"), "expected X01, got {codes:?}");
    assert!(!codes.iter().any(|c| c == "E23"), "E23 is retired, got {codes:?}");
}

/// C37 / C49: `x as Address<I>` needs `I` to be an `extern entity` whose
/// routes the entity of `x` provides with the same signature and `view`ness.
#[test]
fn address_cast_to_an_extern_interface_is_checked() {
    let src = |token_routes: &str, target: &str| {
        format!(
            r#"
extern entity Asset {{
    view route balanceOf(owner: address) -> U256;
    route transfer(to: address, amount: U256) -> bool;
}}
entity Token {{
    routes {{
        #[factory_only]
        constructor() => []
        {token_routes}
    }}
    m_n: u64 {{ in constructor() => 0 }}
}}
entity Vault {{
    identity m_token: Address<Token>
    routes {{
        #[factory_only]
        constructor() => []
        view asset() -> Address<{target}> => [ return(m_token as Address<{target}>) ]
    }}
}}
"#
        )
    };
    let both = "view balanceOf(owner: address) -> U256 => [ return(0) ]\n        transfer(to: address, amount: U256) -> bool => [ return(true) ]";
    let y03 = |codes: &[String], src: &str| {
        let program = parse(src);
        let mut diags = validate(&program);
        diags.extend(check_target_compat(&program, Target::Evm, true));
        let msgs: Vec<String> = diags.iter().filter(|d| d.code == "Y03").map(|d| d.message.clone()).collect();
        assert!(codes.is_empty() || !msgs.is_empty(), "expected Y03 in {src}");
        msgs
    };
    assert!(evm_all_codes(&src(both, "Asset")).is_empty(), "a conforming entity casts");
    let missing = y03(&["Y03".into()], &src("view balanceOf(owner: address) -> U256 => [ return(0) ]", "Asset"));
    assert!(missing[0].contains("`Token` has no route `transfer`"), "{missing:?}");
    let not_view = y03(
        &["Y03".into()],
        &src(&both.replace("view balanceOf", "balanceOf"), "Asset"),
    );
    assert!(not_view[0].contains("`Token::balanceOf` does not match"), "{not_view:?}");
    let entity = y03(&["Y03".into()], &src(both, "Vault"));
    assert!(entity[0].contains("`Vault` is not an `extern entity`"), "{entity:?}");
}

#[test]
fn tuple_destructures_e23_refused_are_admitted() {
    let src = r#"
library L {
    pure fn head(who: address, n: U256) -> (address, U256, bool) { (who, n, n > 0) }
}
pure fn split(a: U256) -> (U256, U256) { (a, a) }

entity X {
    routes {
        #[factory_only]
        constructor() => []
        view dm(a: U256, b: U256) -> U256 => [
            let (q, r) = std::math::divmod(a, b);
            return(q + r)
        ]
        view mm(a: U256, b: U256) -> U256 => [
            let (lo, hi) = std::math::minmax(a, b);
            return(hi - lo)
        ]
        view mdm(a: U256, b: U256, c: U256) -> U256 => [
            let (q, _) = std::math::muldivmod(a, b, c);
            return(q)
        ]
        view lib(who: address, n: U256) -> address => [
            let (w, _, _) = L::head(who, n);
            return(w)
        ]
        view pf(a: U256) -> U256 => [
            let (q, r) = split(a);
            return(q + r)
        ]
        view lit(a: U256, b: U256) -> U256 => [
            let (q, r) = (a, b);
            return(q + r)
        ]
    }
    m_dummy: U256 { in constructor() => 0 }
}
"#;
    let codes = evm_all_codes(src);
    assert!(codes.is_empty(), "every destructure here has typed slots, got {codes:?}");
}

#[test]
fn evm2_e18_tuple_storage_member_errors() {
    // Tuple-typed storage / param positions silently lower to `bytes`.
    let src = r#"
entity X {
    routes {
        view get() -> u64 => [ return(0) ]
    }
    m_pair: (u64, u64) {}
}
"#;
    let codes = evm_compat_codes(src);
    assert!(
        codes.contains(&"E18"),
        "expected E18 for tuple storage, got {:?}",
        codes
    );
}

#[test]
fn evm2_e18_tuple_in_return_type_is_allowed() {
    // Multi-return is the legitimate Solidity lowering of route /
    // pure-fn tuple returns; E18 must NOT fire there.
    let src = r#"
entity X {
    routes {
        view get_pair() -> (u64, u64) => [ return(0, 0) ]
    }
    m_dummy: u64 {}
}
"#;
    let codes = evm_compat_codes(src);
    assert!(
        !codes.contains(&"E18"),
        "E18 must not fire for tuple in return position (multi-return), got {:?}",
        codes
    );
}

#[test]
fn evm2_e19_unknown_generic_errors() {
    let src = r#"
entity X {
    routes {
        view get() -> u64 => [ return(0) ]
    }
    m_box: Box<u64> {}
}
"#;
    let codes = evm_compat_codes(src);
    assert!(
        codes.contains(&"E19"),
        "expected E19 for unknown generic Box<...>, got {:?}",
        codes
    );
}

#[test]
fn evm2_e19_known_generics_allowed() {
    let src = r#"
entity X {
    routes {
        view get() -> u64 => [ return(0) ]
    }
    m_xs: Vec<u64> {}
    m_map: HashMap<address, u64> {}
    m_opt: Option<u64> {}
}
"#;
    let codes = evm_compat_codes(src);
    assert!(
        !codes.contains(&"E19"),
        "Vec/HashMap/Option must be accepted, got {:?}",
        codes
    );
}

#[test]
fn evm2_e20_unknown_simple_type_errors() {
    let src = r#"
entity X {
    routes {
        view get() -> u64 => [ return(0) ]
    }
    m_unknown: TotallyMadeUpType {}
}
"#;
    let codes = evm_compat_codes(src);
    assert!(
        codes.contains(&"E20"),
        "expected E20 for unknown Simple type, got {:?}",
        codes
    );
}

#[test]
fn evm2_e20_type_alias_resolves_through_program() {
    let src = r#"
type Amount = U256

entity X {
    routes {
        view get() -> u64 => [ return(0) ]
    }
    m_total: Amount {}
}
"#;
    let codes = evm_compat_codes(src);
    assert!(
        !codes.contains(&"E20"),
        "type aliases must be accepted, got {:?}",
        codes
    );
}

#[test]
fn lean_l15_unrecognized_hashmap_transform_shape_errors() {
    let src = r#"
entity X {
    routes {
        push(k: address) => []
    }
    m_dummy: u64 {}
    m_map: HashMap<address, u64> {
        in push(k) => k as u64
    }
}
"#;
    let prog = parse(src);
    let codes: Vec<_> = cambrian_transpiler::validate::check_lean_target_compat(&prog)
        .into_iter()
        .map(|d| d.code)
        .collect();
    assert!(
        codes.contains(&"L15"),
        "expected L15 for unrecognised HashMap transform shape on Lean, got {:?}",
        codes
    );
}

#[test]
fn lean_l15_recognised_insert_transform_ok() {
    let src = r#"
entity X {
    routes {
        push(k: address, v: u64) => []
    }
    m_dummy: u64 {}
    m_map: HashMap<address, u64> {
        in push(k, v) => m_map.insert(k, v)
    }
}
"#;
    let prog = parse(src);
    let codes: Vec<_> = cambrian_transpiler::validate::check_lean_target_compat(&prog)
        .into_iter()
        .map(|d| d.code)
        .collect();
    assert!(
        !codes.contains(&"L15"),
        "insert/update/remove must be accepted on Lean, got {:?}",
        codes
    );
}

#[test]
fn lean_l14_unknown_simple_type_errors() {
    let src = r#"
entity X {
    routes {
        view get() -> u64 => [ return(0) ]
    }
    m_unknown: TotallyMadeUpType {}
}
"#;
    let prog = parse(src);
    let codes: Vec<_> = cambrian_transpiler::validate::check_lean_target_compat(&prog)
        .into_iter()
        .filter(|d| d.severity == Severity::Error)
        .map(|d| d.code)
        .collect();
    assert!(
        codes.contains(&"L14"),
        "expected L14 for unknown Simple type on Lean, got {:?}",
        codes
    );
    // Solidity still rejects via E20; Lean must not fire E20.
    let evm = evm_compat_codes(src);
    assert!(evm.contains(&"E20"));
    assert!(!evm.contains(&"L14"));
}

#[test]
fn lean_l14_type_alias_and_string_ok() {
    let src = r#"
type Amount = U256

entity X {
    routes {
        view get() -> u64 => [ return(0) ]
    }
    m_total: Amount {}
    m_label: string {}
}
"#;
    let prog = parse(src);
    let codes: Vec<_> = cambrian_transpiler::validate::check_lean_target_compat(&prog)
        .into_iter()
        .filter(|d| d.severity == Severity::Error)
        .map(|d| d.code)
        .collect();
    assert!(
        !codes.contains(&"L14"),
        "aliases and lowercase string must be accepted, got {:?}",
        codes
    );
}

#[test]
fn evm2_e21_non_primitive_cast_errors() {
    let src = r#"
entity X {
    routes {
        view get() -> u64 => [
            let s = 0 as String;
            return(0)
        ]
    }
    m_dummy: u64 {}
}
"#;
    let codes = evm_compat_codes(src);
    assert!(
        codes.contains(&"E21"),
        "expected E21 for `as String` cast, got {:?}",
        codes
    );
}

#[test]
fn evm2_e21_alias_to_primitive_cast_ok() {
    // `as Amount` where `type Amount = U256` resolves to a real
    // primitive cast — must not flag.
    let src = r#"
type Amount = U256

entity X {
    routes {
        view get() -> u64 => [
            let a = 1 as Amount;
            return(0)
        ]
    }
    m_dummy: u64 {}
}
"#;
    let codes = evm_compat_codes(src);
    assert!(
        !codes.contains(&"E21"),
        "alias-to-primitive cast must be accepted, got {:?}",
        codes
    );
}

// ===========================================================================
// Phase EVM-6 M1 — extern entity well-formedness (V30 / V31 / E22)
// ===========================================================================

#[test]
fn evm6_v30_duplicate_extern_entity_name_errors() {
    let src = r#"
extern entity Token {
    route transfer(amount: U256);
}

extern entity Token {
    route mint(amount: U256);
}

entity Caller {
    routes { constructor() => [] }
    m_dummy: u64 {}
}
"#;
    assert!(
        has_error(src, "V30"),
        "expected V30 for duplicate extern entity, got {:?}",
        errors(src)
    );
}

#[test]
fn evm6_v30_extern_collides_with_real_entity_errors() {
    let src = r#"
extern entity Token {
    route transfer(amount: U256);
}

entity Token {
    routes { constructor() => [] }
    m_supply: U256 {}
}
"#;
    assert!(
        has_error(src, "V30"),
        "expected V30 for extern/real collision, got {:?}",
        errors(src)
    );
}

#[test]
fn evm6_v31_duplicate_route_in_extern_entity_errors() {
    let src = r#"
extern entity Token {
    route transfer(amount: U256);
    route transfer(to: address);
}

entity Caller {
    routes { constructor() => [] }
    m_dummy: u64 {}
}
"#;
    assert!(
        has_error(src, "V31"),
        "expected V31 for duplicate extern route, got {:?}",
        errors(src)
    );
}

#[test]
fn evm6_e22_typed_send_to_undeclared_external_entity_errors() {
    // Without an `extern entity Token { ... }` declaration, the typed
    // send `transfer(amount) ~> m_token` can't lower to a working
    // Solidity call (the empty interface stub omits `transfer`). E22
    // promotes this to a hard validator error.
    let src = r#"
entity Caller {
    routes {
        constructor(t: Address<Token>) => []
        ping(amount: U256) => [
            transfer(amount) ~> m_token
        ]
    }
    m_token: Address<Token> {
        in constructor(t) => t
    }
}
"#;
    let codes = evm_compat_codes(src);
    assert!(
        codes.contains(&"E22"),
        "expected E22 for undeclared external entity, got {:?}",
        codes
    );
}

#[test]
fn evm6_e22_does_not_fire_when_extern_entity_declared() {
    let src = r#"
extern entity Token {
    route transfer(amount: U256);
}

entity Caller {
    routes {
        constructor(t: Address<Token>) => []
        ping(amount: U256) => [
            transfer(amount) ~> m_token
        ]
    }
    m_token: Address<Token> {
        in constructor(t) => t
    }
}
"#;
    let codes = evm_compat_codes(src);
    assert!(
        !codes.contains(&"E22"),
        "E22 must not fire when extern entity is declared, got {:?}",
        codes
    );
}

#[test]
fn evm6_e22_does_not_fire_for_in_program_entity() {
    let src = r#"
entity Token {
    routes {
        constructor() => []
        transfer(amount: U256) => []
    }
    m_supply: U256 {}
}

entity Caller {
    routes {
        constructor(t: Address<Token>) => []
        ping(amount: U256) => [
            transfer(amount) ~> m_token
        ]
    }
    m_token: Address<Token> {
        in constructor(t) => t
    }
}
"#;
    let codes = evm_compat_codes(src);
    assert!(
        !codes.contains(&"E22"),
        "E22 must not fire for in-program entity targets, got {:?}",
        codes
    );
}

// ===========================================================================
// Phase EVM-6 M2 — V32 (deploy arity) and V33 (from-clause arity)
// ===========================================================================

#[test]
fn evm6_v32_deploy_too_few_args_errors() {
    // Child has 1 identity member + constructor takes 1 param → expected
    // arity = 2. Deploying with 1 arg must fail.
    let src = r#"
entity Child {
    identity m_id: u64
    routes {
        constructor(n: u64) => []
    }
    m_n: u64 {
        in constructor(n) => n
    }
}

entity Factory {
    routes {
        spawn(id: u64) => [
            deploy Child (id)
        ]
    }
    m_dummy: u64 {}
}
"#;
    assert!(
        has_error(src, "V32"),
        "expected V32 for too-few deploy args, got {:?}",
        errors(src)
    );
}

#[test]
fn evm6_v32_deploy_too_many_args_errors() {
    let src = r#"
entity Child {
    routes {
        constructor(owner: address) => []
    }
    m_owner: address {
        in constructor(owner) => owner
    }
}

entity Factory {
    routes {
        spawn(owner: address) => [
            deploy Child (owner, 42)
        ]
    }
    m_dummy: u64 {}
}
"#;
    assert!(
        has_error(src, "V32"),
        "expected V32 for too-many deploy args, got {:?}",
        errors(src)
    );
}

#[test]
fn evm6_v32_deploy_correct_arity_no_error() {
    let src = r#"
entity Child {
    identity m_id: u64
    routes {
        constructor(n: u64) => []
    }
    m_n: u64 {
        in constructor(n) => n
    }
}

entity Factory {
    routes {
        spawn(id: u64, n: u64) => [
            deploy Child (id, n)
        ]
    }
    m_dummy: u64 {}
}
"#;
    let codes = errors(src);
    assert!(
        !codes.contains(&"V32"),
        "V32 must not fire for correct arity, got {:?}",
        codes
    );
}

#[test]
fn evm6_v32_deploy_to_extern_entity_skipped() {
    // Extern entity signatures are unknown — V32 must not fire.
    let src = r#"
extern entity Child {
    route initialize(x: U256);
}

entity Factory {
    routes {
        spawn() => [
            deploy Child (1, 2, 3, 4, 5)
        ]
    }
    m_dummy: u64 {}
}
"#;
    let codes = errors(src);
    assert!(
        !codes.contains(&"V32"),
        "V32 must not fire for extern entity deploy, got {:?}",
        codes
    );
}

#[test]
fn evm6_v33_from_entity_multi_arg_non_det_errors() {
    let src = r#"
entity Owner {
    identity m_id: u64
    routes { constructor() => [] }
}

entity Vault {
    routes {
        withdraw(amount: u64)
            from Owner(1, 2) => []
    }
    m_balance: u64 {}
}
"#;
    let codes = evm_compat_codes(src);
    assert!(
        codes.contains(&"V33"),
        "expected V33 for multi-arg from-clause in non-deterministic mode, got {:?}",
        codes
    );
}

#[test]
fn evm6_v33_from_entity_single_arg_non_det_ok() {
    let src = r#"
entity Owner {
    routes { constructor() => [] }
    m_dummy: u64 {}
}

entity Vault {
    routes {
        withdraw(addr: address)
            from Owner(addr) => []
    }
    m_balance: u64 {}
}
"#;
    let codes = evm_compat_codes(src);
    assert!(
        !codes.contains(&"V33"),
        "V33 must not fire for single-arg from-clause in non-deterministic mode, got {:?}",
        codes
    );
}

#[test]
fn evm6_v33_from_entity_wrong_arity_det_errors() {
    let src = r#"
entity Owner {
    identity m_id: u64
    identity m_role: u8
    routes { constructor() => [] }
}

entity Vault {
    routes {
        withdraw(amount: u64)
            from Owner(1) => []
    }
    m_balance: u64 {}
}
"#;
    let codes = evm_compat_codes_det(src);
    assert!(
        codes.contains(&"V33"),
        "expected V33 in deterministic mode when args.len() != identity_count, got {:?}",
        codes
    );
}

#[test]
fn evm6_v33_from_entity_correct_arity_det_ok() {
    let src = r#"
entity Owner {
    identity m_id: u64
    identity m_role: u8
    routes { constructor() => [] }
}

entity Vault {
    routes {
        withdraw(amount: u64)
            from Owner(1, 2) => []
    }
    m_balance: u64 {}
}
"#;
    let codes = evm_compat_codes_det(src);
    assert!(
        !codes.contains(&"V33"),
        "V33 must not fire when args match identity count in deterministic mode, got {:?}",
        codes
    );
}

// ===========================================================================
// BUG-U4 — V62/V63/V64 (factory deploy init-route rules)
// ===========================================================================

fn det_src_with_factory_only(body: &str) -> String {
    format!(
        r#"entity Token {{
    routes {{
        #[factory_only]
        {body}
    }}
    m_x: u64 {{ in constructor() => 0 }}
}}"#,
        body = body
    )
}

#[test]
fn bug_u4_v63_missing_factory_only_det_errors() {
    let src = r#"
entity Token {
    routes {
        constructor() => []
    }
    m_x: u64 { in constructor() => 0 }
}
"#;
    let codes = evm_compat_codes_det(src);
    assert!(
        codes.contains(&"V63"),
        "expected V63 when init route lacks #[factory_only] under deterministic mode, got {:?}",
        codes
    );
    assert!(
        !evm_compat_codes(src).contains(&"V63"),
        "V63 must not fire without deterministic_addresses, got {:?}",
        evm_compat_codes(src)
    );
}

#[test]
fn bug_u4_v63_factory_only_on_init_ok() {
    let src = det_src_with_factory_only("constructor() => []");
    let codes = evm_compat_codes_det(&src);
    assert!(
        !codes.contains(&"V63"),
        "V63 must not fire when #[factory_only] is present, got {:?}",
        codes
    );
}

#[test]
fn bug_u4_v64_factory_only_on_non_init_errors() {
    let src = r#"
entity Token {
    routes {
        constructor() => []
        #[factory_only]
        transfer(to: address) => []
    }
    m_x: u64 {}
}
"#;
    assert!(
        has_error(src, "V64"),
        "expected V64 for #[factory_only] on non-init route, got {:?}",
        errors(src)
    );
}

// ===================================================================
// V65: Option arithmetic is undefined
// ===================================================================

#[test]
fn option_arithmetic_inline_some_is_error() {
    assert!(has_error(
        r#"
        entity E {
            routes {
                constructor() => []
                go() -> u64 => [
                    return(some(1) + 2)
                ]
            }
            m_n: u64 { in constructor() => 0 }
        }
        "#,
        "V65",
    ));
}

#[test]
fn option_arithmetic_let_binding_is_error() {
    assert!(has_error(
        r#"
        entity E {
            routes {
                constructor() => []
                go(n: u64) -> u64 => [
                    let tagged = some(n);
                    return(tagged + n)
                ]
            }
            m_n: u64 { in constructor() => 0 }
        }
        "#,
        "V65",
    ));
}

#[test]
fn option_arithmetic_pure_fn_is_error() {
    assert!(has_error(
        r#"
        pure fn add_opt(x: Option<u64>) -> u64 { x + 1 }
        entity E {
            routes { constructor() => [] }
            m_n: u64 { in constructor() => 0 }
        }
        "#,
        "V65",
    ));
}

#[test]
fn unwrapped_option_arithmetic_ok() {
    assert!(!has_error(
        r#"
        entity E {
            routes {
                constructor() => []
                go(n: u64) -> u64 => [
                    let tagged = some(n);
                    let picked = n + 3;
                    return(picked + n)
                ]
            }
            m_n: u64 { in constructor() => 0 in go(_) => m_n }
        }
        "#,
        "V65",
    ));
}

#[test]
fn bug_u4_v62_init_transform_msg_sender_det_errors() {
    let src = r#"
entity Token {
    routes {
        #[factory_only]
        constructor() => []
    }
    m_owner: address {
        in constructor() => msg::sender
    }
}
"#;
    let codes = evm_compat_codes_det(src);
    assert!(
        codes.contains(&"V62"),
        "expected V62 for msg::sender in constructor transform under deterministic mode, got {:?}",
        codes
    );
    assert!(
        !evm_compat_codes(src).contains(&"V62"),
        "V62 must not fire without deterministic_addresses, got {:?}",
        evm_compat_codes(src)
    );
}

#[test]
fn bug_u4_v62_init_route_body_msg_sender_det_errors() {
    let src = r#"
entity Vault {
    routes {
        #[factory_only]
        constructor(seed: U256) => [
            ~> msg::sender
        ]
    }
    m_seed: U256 {
        in constructor(seed) => seed
    }
}
"#;
    let codes = evm_compat_codes_det(src);
    assert!(
        codes.contains(&"V62"),
        "expected V62 for msg::sender in constructor body under deterministic mode, got {:?}",
        codes
    );
}

#[test]
fn bug_u4_v62_explicit_holder_param_ok() {
    let src = r#"
entity Token {
    routes {
        #[factory_only]
        constructor(holder: address) => []
    }
    m_owner: address {
        in constructor(holder) => holder
    }
}
"#;
    let codes = evm_compat_codes_det(src);
    assert!(
        !codes.contains(&"V62"),
        "V62 must not fire when init route uses explicit param, got {:?}",
        codes
    );
}

#[test]
fn bug_u4_v62_non_init_route_msg_sender_ok() {
    let src = r#"
entity Token {
    routes {
        #[factory_only]
        constructor() => []
        transfer(to: address, amount: U256) => []
    }
    m_balances: HashMap<address, U256> {}
}
"#;
    let codes = evm_compat_codes_det(src);
    assert!(
        !codes.contains(&"V62"),
        "V62 must not fire on non-init routes, got {:?}",
        codes
    );
}

/// Recursively collect project yaml files under a fixture tree.
fn collect_fixture_yamls(dir: &std::path::Path, out: &mut Vec<std::path::PathBuf>) {
    let entries = std::fs::read_dir(dir).expect("read_dir fixtures");
    for entry in entries.flatten() {
        let path = entry.path();
        if path.is_dir() {
            collect_fixture_yamls(&path, out);
        } else if path.extension().is_some_and(|e| e == "yaml" || e == "yml") {
            out.push(path);
        }
    }
}

fn assert_det_evm_fixtures_have_factory_only(
    yamls: &[std::path::PathBuf],
    v62_allowlist: &[&str],
    label: &str,
) {
    assert!(!yamls.is_empty(), "expected at least one deterministic EVM {label} yaml");
    let mut v63_failures = Vec::new();
    let mut v62_failures = Vec::new();
    for yaml in yamls {
        let name = yaml.file_name().and_then(|n| n.to_str()).unwrap_or("");
        let diags = evm_compat_diags_det_from_yaml(yaml);
        if diags.iter().any(|d| d.code == "V63") {
            v63_failures.push(yaml.display().to_string());
        }
        if diags.iter().any(|d| d.code == "V62")
            && !v62_allowlist.iter().any(|a| name.ends_with(a))
        {
            v62_failures.push(yaml.display().to_string());
        }
    }
    assert!(
        v63_failures.is_empty(),
        "V63 on {label} det EVM fixtures (add #[factory_only] on init routes): {:?}",
        v63_failures
    );
    assert!(
        v62_failures.is_empty(),
        "unexpected V62 on {label} det EVM fixtures (fix or allowlist): {:?}",
        v62_failures
    );
}

fn yaml_is_det_evm_project(path: &std::path::Path) -> bool {
    let text = std::fs::read_to_string(path).expect("read project yaml");
    text.contains("target: evm")
        && (text.contains("deterministic_addresses: true")
            || text.contains("deterministic_addresses:true"))
}

fn evm_compat_diags_det_from_yaml(path: &std::path::Path) -> Vec<Diagnostic> {
    let merged = cambrian_transpiler::project::Project::load_merged_pre_catalog(path)
        .expect("load project yaml for evm compat");
    cambrian_transpiler::validate::check_evm_target_compat_with(&merged, true)
}

/// Intentional `msg::sender` in init routes for harness-semantics probes (T-ARCH-015/029).
/// Pending redesign under factory deploy — V63 satisfied via `#[factory_only]`.
const V62_AUDIT_FIXTURE_ALLOWLIST: &[&str] = &[
    "ax01_04_deploy_sender_evm.yaml",
    "ax04_07_ctor_fusion_owner_evm.yaml",
];

#[test]
fn bug_u4_v63_audit_det_evm_fixtures_have_factory_only() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/audit/fixtures");
    let mut yamls = Vec::new();
    collect_fixture_yamls(&root, &mut yamls);
    yamls.retain(|p| yaml_is_det_evm_project(p));
    assert_det_evm_fixtures_have_factory_only(&yamls, V62_AUDIT_FIXTURE_ALLOWLIST, "audit");
}

#[test]
fn bug_u4_v63_harness_det_evm_fixtures_have_factory_only() {
    let manifest = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    let yamls = [
        manifest.join("tests/fixtures/evm_forge_harness/RehearsalToken/project.deterministic.yaml"),
        manifest.join("tests/fixtures/smafd_canonical/project.evm.yaml"),
        manifest.join("tests/fixtures/factory_deploy_mint/project.yaml"),
        manifest.join("tests/fixtures/invariant_deploy_parity/project.evm.yaml"),
    ];
    for yaml in &yamls {
        assert!(yaml.is_file(), "missing harness fixture yaml: {}", yaml.display());
        assert!(
            yaml_is_det_evm_project(yaml),
            "harness corpus yaml must be det EVM: {}",
            yaml.display()
        );
    }
    assert_det_evm_fixtures_have_factory_only(&yamls, &[], "harness");
}

#[test]
fn bug_u4_v63_product_det_evm_fixtures_have_factory_only() {
    let manifest = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    let repo = manifest.join("..");
    let mut yamls: Vec<std::path::PathBuf> = std::fs::read_dir(repo.join("contracts"))
        .expect("read contracts")
        .flatten()
        .map(|e| e.path())
        .filter(|p| {
            p.extension().is_some_and(|e| e == "yaml")
                && p.file_name()
                    .and_then(|n| n.to_str())
                    .is_some_and(|n| n.starts_with("det_"))
        })
        .collect();
    yamls.sort();
    yamls.push(repo.join("examples/governor/project.yaml"));
    yamls.push(repo.join("examples/uniswap-v2/project.yaml"));
    for yaml in &yamls {
        assert!(yaml.is_file(), "missing product det yaml: {}", yaml.display());
        assert!(
            yaml_is_det_evm_project(yaml),
            "product yaml must be det EVM: {}",
            yaml.display()
        );
    }
    assert_det_evm_fixtures_have_factory_only(&yamls, &[], "product");
}

#[test]
fn bug_u4_v63_stdlib_det_evm_fixtures_have_factory_only() {
    let manifest = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    let repo = manifest.join("..");
    let yamls = [
        repo.join("stdlib/token/project.yaml"),
        repo.join("stdlib/vault/project.yaml"),
    ];
    for yaml in &yamls {
        assert!(yaml.is_file(), "missing stdlib det yaml: {}", yaml.display());
        assert!(
            yaml_is_det_evm_project(yaml),
            "stdlib yaml must be det EVM: {}",
            yaml.display()
        );
    }
    assert_det_evm_fixtures_have_factory_only(&yamls, &[], "stdlib");
}

#[test]
fn evm6_v33_from_entity_extern_skipped() {
    // From-clauses to extern entities are skipped (signature unknown).
    let src = r#"
extern entity Owner {
    route ping();
}

entity Vault {
    routes {
        withdraw(amount: u64)
            from Owner(1, 2, 3) => []
    }
    m_balance: u64 {}
}
"#;
    let codes_nd = evm_compat_codes(src);
    let codes_det = evm_compat_codes_det(src);
    assert!(
        !codes_nd.contains(&"V33") && !codes_det.contains(&"V33"),
        "V33 must not fire for from-clauses against extern entities, non-det={:?} det={:?}",
        codes_nd,
        codes_det
    );
}

#[test]
fn evm6_v23_extern_route_lookup_succeeds() {
    // V23 normally reports "route X not found on entity Y" when the
    // typed-send target's route doesn't exist. With the extern entity
    // fallback in place, V23 should look up the route in the extern
    // entity's declared signatures too.
    let src = r#"
extern entity Token {
    route mint(to: address, amount: U256);
}

entity Caller {
    routes {
        constructor(t: Address<Token>) => []
        ping(amount: U256) => [
            transfer(amount) ~> m_token
        ]
    }
    m_token: Address<Token> {
        in constructor(t) => t
    }
}
"#;
    // `transfer` is not in the extern entity's routes, so V23 should fire.
    let errs = errors(src);
    assert!(
        errs.contains(&"V23"),
        "expected V23 when extern route is missing, got {:?}",
        errs
    );
}

// ---------------------------------------------------------------------------
// Phase EVM-P0-C: events + emit + indexed parameters
// ---------------------------------------------------------------------------

#[test]
fn v34_emit_undeclared_event() {
    let src = r#"
entity Token {
    routes {
        ping() => [ emit Missing(0); ]
    }
    m_x: U256 {}
}
"#;
    let errs = errors(src);
    assert!(
        errs.contains(&"V34"),
        "expected V34 for undeclared event, got {:?}",
        errs
    );
}

#[test]
fn v35_emit_arity_mismatch() {
    let src = r#"
entity Token {
    event Ping(a: U256, b: U256);
    routes {
        bump() => [ emit Ping(1); ]
    }
    m_x: U256 {}
}
"#;
    let errs = errors(src);
    assert!(
        errs.contains(&"V35"),
        "expected V35 for arity mismatch, got {:?}",
        errs
    );
}

#[test]
fn v36_too_many_indexed_params() {
    // V36 is the EVM ABI-log topic limit — Domains([Evm]), so it fires via
    // check_target_compat on EVM-domain targets, not in target-less validate.
    let src = r#"
entity Token {
    event Bad(indexed a: address, indexed b: address, indexed c: address, indexed d: address);
    routes { ping() => [] }
    m_x: U256 {}
}
"#;
    let prog = parse(src);
    assert!(
        !errors(src).contains(&"V36"),
        "V36 must not fire in target-less validate"
    );
    for target in [Target::Evm, Target::Lean] {
        let errs: Vec<_> = check_target_compat(&prog, target, false)
            .into_iter()
            .filter(|d| d.severity == Severity::Error)
            .map(|d| d.code)
            .collect();
        assert!(
            errs.contains(&"V36"),
            "expected V36 for >3 indexed params on {target:?}, got {errs:?}"
        );
    }
    let ack: Vec<_> = check_target_compat(&prog, Target::AckiNacki, false)
        .into_iter()
        .map(|d| d.code)
        .collect();
    assert!(
        !ack.contains(&"V36"),
        "V36 must not fire on the TVM domain, got {ack:?}"
    );
}

#[test]
fn evm_p0_c_valid_event_emit_passes() {
    let src = r#"
entity Token {
    event Transfer(indexed src: address, indexed dst: address, value: U256);
    routes {
        send(dst: address, amount: U256) => [
            emit Transfer(msg::sender, dst, amount);
        ]
    }
    m_x: U256 {}
}
"#;
    let errs = errors(src);
    let unrelated: Vec<_> = errs
        .iter()
        .filter(|c| matches!(**c, "V34" | "V35"))
        .collect();
    assert!(
        unrelated.is_empty(),
        "well-formed event/emit unexpectedly errored: {:?}",
        errs
    );
    let evm: Vec<_> = check_target_compat(&parse(src), Target::Evm, false)
        .into_iter()
        .map(|d| d.code)
        .collect();
    assert!(
        !evm.contains(&"V36"),
        "3 indexed params must pass V36: {evm:?}"
    );
}

// ---------------------------------------------------------------------------
// Phase EVM-P0-D: custom errors + throw
// ---------------------------------------------------------------------------

#[test]
fn v38_throw_undeclared_error() {
    let src = r#"
entity Vault {
    routes {
        ping() => [ throw Missing() ]
    }
    m_x: U256 {}
}
"#;
    let errs = errors(src);
    assert!(
        errs.contains(&"V38"),
        "expected V38 for undeclared error, got {:?}",
        errs
    );
}

#[test]
fn v39_throw_arity_mismatch() {
    let src = r#"
entity Vault {
    error Insufficient(have: U256, need: U256);
    routes {
        bump() => [ throw Insufficient(1) ]
    }
    m_x: U256 {}
}
"#;
    let errs = errors(src);
    assert!(
        errs.contains(&"V39"),
        "expected V39 for arity mismatch, got {:?}",
        errs
    );
}

#[test]
fn evm_p0_d_valid_custom_error_passes() {
    let src = r#"
entity Vault {
    error Insufficient(have: U256, need: U256);
    error Unauthorized();
    routes {
        withdraw(amount: U256) where amount > 0 : throw Unauthorized() => [
            throw Insufficient(amount, m_x)
        ]
    }
    m_x: U256 {}
}
"#;
    let errs = errors(src);
    let unrelated: Vec<_> = errs
        .iter()
        .filter(|c| matches!(**c, "V38" | "V39"))
        .collect();
    assert!(
        unrelated.is_empty(),
        "well-formed custom error unexpectedly errored: {:?}",
        errs
    );
}

// ---------------------------------------------------------------------------
// Phase EVM-P0-E: receive / fallback validation (EVM target only)
// ---------------------------------------------------------------------------

#[test]
fn v40_receive_must_be_accept() {
    let src = r#"
entity Vault {
    routes {
        receive() => []
    }
    m_x: U256 {}
}
"#;
    let errs = evm_compat_codes(src);
    assert!(
        errs.contains(&"V40"),
        "expected V40 when receive is not accept, got {:?}",
        errs
    );
}

#[test]
fn v40_receive_with_params_rejected() {
    let src = r#"
entity Vault {
    routes {
        accept receive(amount: U256) => []
    }
    m_x: U256 {}
}
"#;
    let errs = evm_compat_codes(src);
    assert!(
        errs.contains(&"V40"),
        "expected V40 for receive with params, got {:?}",
        errs
    );
}

#[test]
fn v41_duplicate_receive() {
    let src = r#"
entity Vault {
    routes {
        accept receive() => []
        accept receive() => []
    }
    m_x: U256 {}
}
"#;
    let errs = evm_compat_codes(src);
    assert!(
        errs.contains(&"V41"),
        "expected V41 for duplicate receive, got {:?}",
        errs
    );
}

#[test]
fn v41_duplicate_fallback() {
    let src = r#"
entity Vault {
    routes {
        fallback() => []
        fallback() => []
    }
    m_x: U256 {}
}
"#;
    let errs = evm_compat_codes(src);
    assert!(
        errs.contains(&"V41"),
        "expected V41 for duplicate fallback, got {:?}",
        errs
    );
}

#[test]
fn evm_p0_e_valid_receive_passes() {
    let src = r#"
entity Vault {
    routes {
        accept receive() => []
        fallback() => []
    }
    m_x: U256 {}
}
"#;
    let errs = evm_compat_codes(src);
    let unrelated: Vec<_> = errs
        .iter()
        .filter(|c| matches!(**c, "V40" | "V41"))
        .collect();
    assert!(
        unrelated.is_empty(),
        "well-formed receive/fallback unexpectedly errored: {:?}",
        errs
    );
}

#[test]
fn evm_p0_e_non_evm_target_does_not_enforce_v40() {
    // `receive()` and `fallback()` are normal route names on TVM
    // (Acki Nacki) target. The base `validate()` pass must not flag
    // V40/V41 — these checks belong to the EVM-target compat pass.
    let src = r#"
entity Vault {
    routes {
        receive() => []
        fallback() => []
    }
    m_x: U256 {}
}
"#;
    let errs = errors(src);
    let related: Vec<_> = errs
        .iter()
        .filter(|c| matches!(**c, "V40" | "V41"))
        .collect();
    assert!(
        related.is_empty(),
        "V40/V41 must not fire from base validate() — they're EVM-only: {:?}",
        errs
    );
}

// ===================================================================
// L16: namespaced call with no Lean lowering (UPSTREAM B-33)
// ===================================================================

fn lean_compat_codes(src: &str) -> Vec<&'static str> {
    let prog = parse(src);
    check_target_compat(&prog, Target::Lean, false)
        .into_iter()
        .filter(|d| d.severity == Severity::Error)
        .map(|d| d.code)
        .collect()
}

#[test]
fn muldivmod_lowers_on_lean() {
    let src = r#"
entity E {
    routes {
        constructor() => []
        go(a: u64, b: u64, m: u64) => [
            let q = std::math::muldivmod(a, b, m);
            return()
        ]
        view peek() -> u64 => [ return(m_x) ]
    }
    m_x: u64 { in constructor() => 0 in go(a, b, m) => a + b + m }
}
"#;
    // `std::math::muldivmod` lowers on Lean over the full-width product
    // (`test_hardening_port_fixes::forms_lake_build` builds it).
    let errs = lean_compat_codes(src);
    assert!(!errs.contains(&"L16"), "muldivmod has a Lean lowering, got {errs:?}");
}

#[test]
fn l16_format_with_many_values_rejected_in_lean_pure_fn() {
    let src = r#"
pure fn show(a: u64, b: u64) -> String { std::str::format("{} {}", a, b) }
entity E {
    routes {
        constructor() => []
        go(a: u64, b: u64) => [
            let s = std::str::format("{} {}", a, b);
            return()
        ]
    }
    m_x: u64 { in constructor() => 0 in go(_, _) => m_x + 1 }
}
"#;
    let d = check_target_compat(&parse(src), Target::Lean, true);
    let l16: Vec<_> = d.iter().filter(|d| d.code == "L16").map(|d| d.message.as_str()).collect();
    assert!(
        l16.len() == 1 && l16[0].contains("pure fn 'show'"),
        "expected one L16 for std::str::format/3 in the pure fn only, got {d:?}"
    );
}

#[test]
fn l16_supported_std_math_min_is_silent() {
    let src = r#"
entity E {
    routes {
        constructor() => []
        go(a: u64, b: u64) => []
    }
    m_x: u64 { in constructor() => 0 in go(a, b) => std::math::min(a, b) }
}
"#;
    let errs = lean_compat_codes(src);
    assert!(
        !errs.contains(&"L16") && !errs.contains(&"L13"),
        "std::math::min/2 must be accepted on Lean, got {errs:?}"
    );
}

#[test]
fn l13_crypto_still_not_l16() {
    let src = r#"
entity E {
    routes {
        constructor() => []
        go(data: bytes) => []
    }
    m_x: u64 { in constructor() => 0 in go(data) => std::crypto::sha256(data) }
}
"#;
    let errs = lean_compat_codes(src);
    assert!(
        errs.contains(&"L13"),
        "expected L13 for std::crypto::sha256, got {errs:?}"
    );
    assert!(
        !errs.contains(&"L16"),
        "crypto must stay L13, not L16: {errs:?}"
    );
}

// ===================================================================
// T40 (retired, P11b-6e-3d): an `assume` with no Solidity lowering is X01
// ===================================================================

const T40_ENTITY: &str = r#"
    entity Vault {
        routes {
            #[factory_only]
            constructor() => []
            deposit(amount: U256) => []
        }
        m_balance: U256 {
            in constructor() => 0
            in deposit(amount) => m_balance + amount
        }
    }
"#;

fn evm_t40(tail: &str) -> Vec<Diagnostic> {
    let prog = parse(&format!("{T40_ENTITY}{tail}"));
    check_target_compat(&prog, Target::Evm, true)
        .into_iter()
        .filter(|d| d.code == "X01" || d.code == "T40")
        .collect()
}

#[test]
fn t40_property_unlowerable_assume() {
    let d = evm_t40(
        r#"property "f" (x: U256) for Vault {
            assume cam_encode<U256>(x) == x
            call deposit(x)
            fuzz { x in 1..100 }
        }"#,
    );
    assert!(
        d.iter().any(|d| d.severity == Severity::Error && d.code == "X01" && d.message.contains("property \"f\"") && d.message.contains("cam_encode")),
        "{d:?}"
    );
}

#[test]
fn t40_single_invariant_unlowerable_assume() {
    let d = evm_t40(
        r#"invariant "inv" for Vault {
            action deposit(amount: U256) {
                bound amount in 1..100
                assume cam_encode<U256>(amount) == amount
            }
            check m_balance >= 0
        }"#,
    );
    assert!(
        d.iter().any(|d| d.code == "X01" && d.message.contains("invariant \"inv\"") && d.message.contains("cam_encode")),
        "{d:?}"
    );
}

#[test]
fn t40_multi_invariant_unlowerable_assume() {
    let d = evm_t40(
        r#"invariant "multi" for { v: Vault, w: Vault } {
            action v.deposit(amount: U256) {
                assume cam_encode<U256>(amount) == amount
            }
            check v.m_balance >= 0
        }"#,
    );
    assert!(
        d.iter().any(|d| d.code == "X01" && d.message.contains("invariant \"multi\"") && d.message.contains("cam_encode")),
        "{d:?}"
    );
}

#[test]
fn t40_multi_invariant_qualified_assume_accepted() {
    let d = evm_t40(
        r#"invariant "multi" for { v: Vault, w: Vault } {
            action v.deposit(amount: U256) {
                assume amount + v.m_balance < 1000 && w.m_balance <= v.m_balance
            }
            check v.m_balance >= 0
        }"#,
    );
    assert!(d.is_empty(), "{d:?}");
}

#[test]
fn t40_lowerable_assumes_accepted() {
    let d = evm_t40(
        r#"property "f" (x: U256) for Vault {
            assume x != 7 && x % 2 == 0
            call deposit(x)
            fuzz { x in 1..100 }
        }
        invariant "inv" for Vault {
            action deposit(amount: U256) { assume amount + m_balance < 1000 }
            check m_balance >= 0
        }"#,
    );
    assert!(d.is_empty(), "{d:?}");
}

#[test]
fn t40_not_bound_to_lean() {
    let prog = parse(&format!(
        "{T40_ENTITY}{}",
        r#"property "f" (x: U256) for Vault {
            assume cam_encode<U256>(x) == x
            call deposit(x)
            fuzz { x in 1..100 }
        }"#
    ));
    let lean = check_target_compat(&prog, Target::Lean, true);
    assert!(!lean.iter().any(|d| d.code == "T40" || d.code == "X01"), "{lean:?}");
}

const TYPED_REVERT_ENTITY: &str = r#"
error TooBig(limit: u64);
entity C {
    routes {
        bump(v: u64) where v < 10 : throw TooBig(10) => []
    }
    m_x: u64 { in bump(v) => m_x + v }
}
"#;

fn typed_revert_src(steps: &str) -> String {
    format!("{TYPED_REVERT_ENTITY}\ntest \"t\" for C {{\n{steps}\n}}")
}

#[test]
fn t41_typed_revert_names_a_declared_error_with_its_arity() {
    assert!(!errors(&typed_revert_src("call bump(11)\nexpect throw TooBig(10)")).contains(&"T41"));
    assert!(!errors(&typed_revert_src("call bump(11)\nexpect panic 0x11")).contains(&"T41"));
    assert!(errors(&typed_revert_src("call bump(11)\nexpect throw Missing(1)")).contains(&"T41"));
    assert!(errors(&typed_revert_src("call bump(11)\nexpect throw TooBig(1, 2)")).contains(&"T41"));
    assert!(errors(&typed_revert_src("call bump(11)\nexpect throw TooBig()")).contains(&"T41"));
}

#[test]
fn t41_one_revert_assertion_per_call() {
    for steps in [
        "call bump(11)\nexpect throw TooBig(10)\nexpect throw 1",
        "call bump(11)\nexpect throw 1\nexpect panic 0x11",
        "call bump(11)\nexpect panic 0x11\nexpect throw TooBig(10)",
    ] {
        assert!(errors(&typed_revert_src(steps)).contains(&"T41"), "{steps}");
    }
    let separate = "call bump(11)\nexpect throw TooBig(10)\ncall bump(12)\nexpect panic 0x11";
    assert!(!errors(&typed_revert_src(separate)).contains(&"T41"));
}

#[test]
fn t42_typed_reverts_lower_on_foundry_and_lean_calls_deploys_and_inits() {
    for steps in ["call bump(11)\nexpect throw TooBig(10)", "call bump(11)\nexpect panic 0x11"] {
        let src = typed_revert_src(steps);
        assert!(!errors(&src).contains(&"T42"), "T42 is target-specific");
        for target in [Target::Evm, Target::Lean] {
            assert!(!target_errors(&src, target).contains(&"T42"), "{target:?}: {steps}");
        }
        assert!(target_errors(&src, Target::AckiNacki).contains(&"T42"), "{steps}");
        let predictable = LeanSettings { predictable: true, nat: false, ..LeanSettings::default() };
        let codes: Vec<_> = check_target_compat_with(&parse(&src), Target::Lean, true, predictable)
            .into_iter()
            .map(|d| d.code)
            .collect();
        assert!(codes.contains(&"T42"), "the predictable profile refuses {steps}: {codes:?}");
    }
    let numeric = typed_revert_src("call bump(11)\nexpect throw 1");
    assert!(!target_errors(&numeric, Target::Evm).contains(&"T42"));

    let refused = r#"
record Pair { a: u64, b: u64 }
error TooBig(limit: u64);
error BadPair(p: Pair);
entity C {
    routes {
        #[factory_only] constructor(v: u64) where v < 10 : throw TooBig(10) => []
        bump(v: u64) where v < 10 : throw BadPair(Pair { a: 1, b: 2 }) => []
    }
    m_x: u64 { in constructor(v) => v in bump(v) => m_x + v }
}
"#;
    // (steps, refused on Foundry, refused on Lean)
    for (steps, evm, lean) in [
        // The factory bubbles constructor / `initialize` revert data unchanged.
        ("call constructor(11)\nexpect throw TooBig(10)", false, false),
        // A Lean `deploy` installs the peer's state without running its constructor.
        ("deploy c = C(11)\nexpect throw TooBig(10)", false, true),
        // Lean compares record payloads exactly; Foundry renders scalars only.
        ("call constructor(1)\ncall bump(11)\nexpect throw BadPair(Pair { a: 1, b: 2 })", true, false),
        ("expect panic 0x11", true, true),
    ] {
        let src = format!("{refused}\ntest \"t\" for C {{\n{steps}\n}}");
        let codes = target_errors(&src, Target::Evm);
        assert_eq!(codes.contains(&"T42"), evm, "Foundry, {steps}: {codes:?}");
        let codes = target_errors(&src, Target::Lean);
        assert_eq!(codes.contains(&"T42"), lean, "Lean, {steps}: {codes:?}");
    }
    let keyed = r#"
error Keyed(m: HashMap<address, u64>);
entity C {
    routes {
        bump(v: u64) => []
    }
    m_x: u64 { in bump(v) => m_x + v }
}
test "t" for C {
    call bump(1)
    expect throw Keyed({})
}
"#;
    assert!(target_errors(keyed, Target::Lean).contains(&"T42"), "Lean cannot compare a HashMap payload");
}

// ===================================================================
// Checker diagnostics: Y (type errors), X01 (no Solidity lowering), E31
// ===================================================================

#[test]
fn checker_type_and_constant_errors_fire_on_evm_and_lean_only() {
    let src = "library L { const D: U256 = 1 / 0 const O: u8 = 200 + 100 }
        pure fn f(a: bool) -> U256 { a + 1 }
        pure fn g(s: String) -> Option<u64> { std::str::parse_u64(s, 10) }
        entity A { routes { go() => [] } }";
    let evm = target_errors(src, Target::Evm);
    for code in ["E31", "Y01", "X01"] {
        assert!(evm.contains(&code), "evm {code}: {evm:?}");
    }
    let lean = target_errors(src, Target::Lean);
    assert!(lean.contains(&"E31") && lean.contains(&"Y01"), "{lean:?}");
    assert!(!lean.contains(&"X01"), "{lean:?}");
    let acki = target_errors(src, Target::AckiNacki);
    assert!(!acki.iter().any(|c| c.starts_with('Y') || *c == "E31" || *c == "X01"), "{acki:?}");
}

#[test]
fn inner_map_length_is_x01_on_solidity_only() {
    let src = std::fs::read_to_string(
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/lean_indexed_map/IndexedMap.cam"),
    )
    .unwrap();
    let evm = check_target_compat(&parse(&src), Target::Evm, true);
    for route in ["count", "empty"] {
        assert!(
            evm.iter().any(|d| d.code == "X01" && d.message.contains(&format!("IndexedMap::{route}"))),
            "{route}: {evm:?}"
        );
    }
    assert!(!evm.iter().any(|d| d.code == "X01" && d.message.contains("outerCount")), "{evm:?}");
    assert!(!target_errors(&src, Target::Lean).contains(&"X01"));
}

#[test]
fn format_checks_its_template_against_its_values() {
    let src = r#"entity F {
    routes {
        #[factory_only]
        constructor() => []
        view few(a: u64, b: u64) -> String => [ return(std::str::format("{}", a, b)) ]
        view many(a: u64) -> String => [ return(std::str::format("{} {}", a)) ]
        view bare(a: u64) -> String => [ return(std::str::format(a)) ]
        view hex(a: u64) -> String => [ return(std::str::format("{:x}", a)) ]
        view wide(a: u64) -> String => [ return(std::str::format("{:79}", a)) ]
        view lone(a: u64) -> String => [ return(std::str::format("{}}", a)) ]
        view flag(b: bool) -> String => [ return(std::str::format("{}", b)) ]
        view ok(a: i64, b: u8, s: String) -> String => [ return(std::str::format("{{[{:06}]{:3}{:78}}}", a, b, s)) ]
    }
}"#;
    for target in [Target::Evm, Target::Lean] {
        let d = check_target_compat(&parse(src), target, true);
        let has = |code: &str, route: &str| d.iter().any(|d| d.code == code && d.message.contains(&format!("F::{route}")));
        assert!(has("Y04", "few") && has("Y04", "many"), "{target:?}: {d:?}");
        for route in ["bare", "hex", "wide", "lone", "flag"] {
            assert!(has("Y01", route), "{target:?} {route}: {d:?}");
        }
        assert!(!d.iter().any(|d| d.message.contains("F::ok")), "{target:?}: {d:?}");
    }
}

#[test]
fn address_ordering_and_empty_string_addresses_are_refused_in_routes() {
    let src = "record R { who: address, n: U256 }
        event Paid(to: address, v: U256);
        pure fn take(a: address) -> U256 { 1 }
        entity A {
            routes {
                #[factory_only]
                constructor() => []
                view lt(a: address, b: address) -> bool => [ return(a < b) ]
                view ge(t: Address<A>, b: address) -> bool => [ return(t >= b) ]
                view snd() -> bool => [ return(msg::sender > m_o) ]
                view z() -> address => [ return(\"\") ]
                view eqz() -> bool => [ return(m_o == \"\") ]
                view eqp(a: address) -> bool => [ return(a != \"\") ]
                wz() where (m_o != \"\") : throw 1 => []
                view fa() -> U256 => [ return(take(\"\")) ]
                view rec() -> U256 => [ let r = R { who: \"\", n: 1 }; return(r.n) ]
                pay() => [ emit Paid(\"\", 1); ]
                set() => []
                ok(a: address, b: address) -> bool => [ return((a as U256) < (b as U256)) ]
                okeq(a: address) -> bool => [ return(a == m_o) ]
                view weq(t: Address<A>, a: address) -> bool => [ return(t == a) ]
                view teq(t: Address<A>, u: Address<B>) -> bool => [ return(t != u) ]
            }
            m_o: address { in constructor() => 0 as address in set() => 0 as address }
        }
        entity B {
            routes { #[factory_only] constructor() => [] }
            m_n: u64 { in constructor() => 0 }
        }";
    for target in [Target::Evm, Target::Lean] {
        let diags: Vec<(&str, String)> = check_target_compat(&parse(src), target, true)
            .into_iter()
            .filter(|d| d.code == "Y01" || d.code == "Y03")
            .map(|d| (d.code, d.message))
            .collect();
        let has = |code: &str, route: &str| {
            diags
                .iter()
                .any(|(c, m)| *c == code && m.contains(&format!("A::{route}")))
        };
        for route in ["lt", "ge", "snd", "eqz", "eqp"] {
            assert!(has("Y03", route), "{target:?} {route}: {diags:#?}");
        }
        for route in ["z", "fa", "rec", "pay"] {
            assert!(has("Y01", route), "{target:?} {route}: {diags:#?}");
        }
        assert!(!has("Y03", "ok") && !has("Y01", "okeq"), "{target:?}: {diags:#?}");
        assert!(!has("Y03", "weq"), "`Address<E>` widens to `address`: {diags:#?}");
        assert!(
            diags.iter().any(|(c, m)| *c == "Y03"
                && m.contains("A::teq")
                && m.contains("address different entities")),
            "{target:?}: {diags:#?}"
        );
        assert!(!has("Y03", "wz"), "V20 reports it: {diags:#?}");
        assert_eq!(diags.len(), 10, "{target:?}: {diags:#?}");
    }
    let acki = target_errors(src, Target::AckiNacki);
    assert!(!acki.iter().any(|c| *c == "Y01" || *c == "Y03"), "{acki:?}");
    assert!(errors(src).contains(&"V20"));
}

#[test]
fn c17_implicit_narrowing_in_routes_is_y01_and_context_fields_are_u256() {
    let src = "pure fn small(x: u64) -> u64 { x }
        entity A {
            routes {
                #[factory_only]
                constructor() => []
                stamp() => []
                view clock() -> u64 => [ return(sys::timestamp) ]
                view paid() -> u128 => [ return(msg::value) ]
                view arg(x: U256) -> u64 => [ return(small(x)) ]
                view lim(a: u64, b: u64) -> u64 => [ return(std::math::min(a, b)) ]
                view lit() -> u64 => [ return(std::math::clamp(150, 0, 100)) ]
                view cast() -> u64 => [ return(sys::timestamp as u64) ]
                view wide() -> U256 => [ return(sys::timestamp) ]
                view tup(n: u64) -> u64 => [ let v = if n > 0 { let (a, b) = (n, n); a } else { 0 }; return(v) ]
            }
            m_t: u64 { in constructor() => 0 in stamp() => sys::now }
        }";
    for target in [Target::Evm, Target::Lean] {
        let diags: Vec<(&str, String)> = check_target_compat(&parse(src), target, true)
            .into_iter()
            .filter(|d| d.code == "Y01")
            .map(|d| (d.code, d.message))
            .collect();
        let has = |route: &str| diags.iter().any(|(_, m)| m.contains(&format!("A::{route}`")));
        for route in ["clock", "paid", "arg", "stamp"] {
            assert!(has(route), "{target:?} {route}: {diags:#?}");
        }
        assert!(
            diags.iter().all(|(_, m)| m.contains("narrowing needs an explicit `as")),
            "{diags:#?}"
        );
        assert_eq!(diags.len(), 4, "{target:?}: {diags:#?}");
    }
    let acki = target_errors(src, Target::AckiNacki);
    assert!(!acki.contains(&"Y01"), "{acki:?}");
}

// ===================================================================
// E16: send options on EVM and Lean
// ===================================================================

#[test]
fn tvm_send_options_are_refused_on_evm_and_lean() {
    let src = "entity S { routes {
        ping(x: U256) => []
        a(to: address, v: U256) => [ ~> to with {value: v, flags: 128} ]
        b(to: address, v: U256) => [ for i in 0..3 => [ ~> to with {value: v, bounce: true} ] ]
        c(to: address, v: U256, d: bytes) => [ ~> to with {value: v, data: d, payload: d} ]
        d(to: Address<S>, v: U256) => [ ping(v) ~> to with {value: v, data: 0} ]
        e(to: address, v: U256) => [ if v > 0 => [ ~> to with {value: v, value: v} ] ]
    } }";
    for target in [Target::Evm, Target::Lean] {
        let messages: Vec<String> = check_target_compat(&parse(src), target, true)
            .into_iter()
            .filter(|d| d.code == "E16")
            .map(|d| d.message)
            .collect();
        assert_eq!(messages.len(), 5, "{target:?}: {messages:#?}");
        assert!(messages[0].contains("`flags` is TVM-only"), "{}", messages[0]);
        assert!(messages[1].contains("`bounce` is TVM-only"), "{}", messages[1]);
        assert!(messages[2].contains("`data` and `payload` are the same option"), "{}", messages[2]);
        assert!(messages[3].contains("`data` applies only to a raw transfer"), "{}", messages[3]);
        assert!(messages[4].contains("`value` is given twice"), "{}", messages[4]);
    }
    assert!(!target_errors(src, Target::AckiNacki).contains(&"E16"));
}

#[test]
fn evm_send_options_are_accepted() {
    let src = "entity S { routes {
        a(to: address, v: U256, d: bytes) => [ ~> to with {value: v, data: d} ]
        b(to: address, v: U256, d: bytes) => [ ~> to with {payload: d} ]
        c(to: address, v: U256) => [ ~> to with {value: v} ]
    } }";
    for target in [Target::Evm, Target::Lean] {
        assert!(!target_errors(src, target).contains(&"E16"), "{target:?}");
    }
}

#[test]
/// Foundry and the Lean call log check `expect effects` exactly (P9-2): an
/// effect neither can name is refused on both EVM-domain targets.
fn unobservable_effects_are_refused_on_the_evm_domain() {
    let src = "entity P { routes { #[factory_only] constructor() => [] hit(n: u64) => [] } }
        entity Q { routes { #[factory_only] constructor() => [] hit(n: u64) => [] } }
        entity C { routes { #[factory_only] constructor(v: u64) => [] } identity m_id: u64 }
        entity A {
            routes {
                #[factory_only]
                constructor() => []
                go() => []
                private inner(n: u64) => []
            }
        }
        test \"ambiguous\" for A { call go() expect effects [hit(1) ~> 0x01 as address] }
        test \"resolved\" for A { call go() expect effects [hit(1) ~> P.address()] }
        test \"private\" for A { call go() expect effects [inner(1) ~> A.address()] }
        test \"arity\" for A { call go() expect effects [deploy C(1)] }
        test \"deploy ok\" for A { call go() expect effects [deploy C(1, 2)] }
        test \"after deploy\" for A { deploy p = P() expect effects [] }
        test \"platform\" for A { call go() expect effects [rawReserve(1, 0)] }";
    for target in [Target::Evm, Target::Lean] {
        let diags: Vec<(&str, String)> = check_target_compat(&parse(src), target, true)
            .into_iter()
            .filter(|d| d.severity == Severity::Error && (d.code == "X02" || d.code == "E11"))
            .map(|d| (d.code, d.message))
            .collect();
        let has = |code: &str, test: &str| diags.iter().any(|(c, m)| *c == code && m.contains(&format!("'{test}'")));
        for test in ["ambiguous", "private", "arity", "after deploy"] {
            assert!(has("X02", test), "{target:?} {test}: {diags:#?}");
        }
        assert!(has("E11", "platform"), "{target:?}: {diags:#?}");
        for test in ["resolved", "deploy ok"] {
            assert!(!diags.iter().any(|(_, m)| m.contains(&format!("'{test}'"))), "{target:?} {test}: {diags:#?}");
        }
        assert!(diags.iter().any(|(_, m)| m.contains("declared by P, Q")), "{target:?}: {diags:#?}");
    }
}

// ===================================================================
// L19: Lean total boundary (specification expressions that fail on EVM)
// ===================================================================

const L19_SRC: &str = r#"
pure fn half(a: u64, b: u64) -> u64 { a / b }
entity Tot {
    event Got(v: u64);
    routes {
        #[factory_only] constructor() => []
        put(v: u64) => [ emit Got(v); ]
        view get() -> u64 => [ return(m_x) ]
    }
    m_x: u64 { in put(v) => v }
    m_y: u64 = 1 { }
}

property "assume div" (a: u64, b: u64) for Tot {
    assume a / b > 1
    call put(a)
    expect state { m_x: a }
    fuzz { a in 0..10, b in 0..10 }
}

test "constant divisors" for Tot with { m_x: 9 / 3 } {
    call put(4)
    expect emit Got(8 / 2)
}

test "pure in expect" for Tot {
    call put(4)
    expect state { m_x: half(8, 2) }
}

test "narrowing argument" for Tot {
    call put(m_y)
    expect state { m_x: (m_x + 1) as u8 }
}

invariant "inv" for Tot {
    track { let start = m_x / m_y }
    derived ratio() -> u64 { return m_x / m_y }
    action put(v: u64) {
        assume v / m_y < 100
    }
    action get() {
        skip if m_x / m_y == 7
    }
    check m_x / m_y <= m_x
}
"#;

const L9_L11_SRC: &str = r#"
entity P {
    routes {
        #[factory_only]
        init create() => []
        bump(n: u64) -> u64 => [ return(m_v + n) ]
        narrow(n: U256) -> u8 => [ return(n as u8) ]
        cap_bump() => [ var y = bump(1) ~> P.address(); ]
        cap_narrow() => [ var z = narrow(300) ~> P.address(); ]
        cap_guarded(k: u64) where k > 0 : throw 3 => [ var y = bump(k) ~> P.address(); ]
        send_bump() => [ bump(1) ~> P.address() ]
        call_bump() => [ call bump(1) ]
        call_guarded(k: u64) where k > 0 : throw 4 => [ call bump(k) ]
    }
    m_v: u64 { in create() => 0 }
}
"#;

/// L9 / L11 read the Lean fail-mode fact under the project's numerics, so they
/// fire exactly where Lean codegen would emit its `-- L9:` / `-- L11:` sentinel.
#[test]
fn l9_l11_follow_the_lean_fail_mode_under_project_numerics() {
    let routes = |lean: LeanSettings| -> Vec<String> {
        let mut v: Vec<String> = check_target_compat_with(&parse(L9_L11_SRC), Target::Lean, true, lean)
            .into_iter()
            .filter(|d| d.code == "L9" || d.code == "L11")
            .map(|d| format!("{} {}", d.code, d.message.split('\'').nth(3).unwrap_or("")))
            .collect();
        v.sort();
        v
    };
    assert_eq!(
        routes(LeanSettings { nat: false, overflow_panic: true, ..LeanSettings::default() }),
        ["L11 send_bump", "L9 cap_bump", "L9 cap_narrow"]
    );
    assert_eq!(routes(LeanSettings { nat: false, ..LeanSettings::default() }), ["L9 cap_narrow"]);
    assert!(routes(LeanSettings::default()).is_empty());
}

/// A Lean member transform reading `^m` of a transform that can fail under the
/// project's numerics is X01; the legacy member printer would read a
/// `RouteResult` as a value.
/// P11b-6f: the default Lean profile prints pure fns only from the checked IR,
/// which has no `let some(..)` / `let none` in a `pure fn` (use `match`); Lean
/// refuses it like Solidity instead of falling back to the legacy printer.
#[test]
fn x01_lean_let_some_or_none_in_a_pure_fn() {
    for body in ["let some(x) = o; x", "let none = o; 0"] {
        let src = format!(
            "pure fn f(o: Option<u64>) -> u64 {{ {body} }}
             entity E {{ routes {{ init create() => [] }} m_n: u64 {{ in create() => f(some(7)) }} }}"
        );
        let lean = target_errors(&src, Target::Lean);
        assert!(lean.contains(&"X01"), "{body}: {lean:?}");
        assert!(target_errors(&src, Target::Evm).contains(&"X01"), "{body}");
    }
}

#[test]
fn x01_lean_transform_reads_a_failing_temporal_member() {
    let src = r#"
entity P {
    routes {
        #[factory_only] constructor() => []
        put(v: u64) => []
        set(v: u64) => []
    }
    m_x: u64 { in constructor() => 0 in put(v) => m_x + v in set(v) => v }
    m_snap: u64 { in constructor() => 0 in put(v) => ^m_x in set(v) => ^m_x }
}
"#;
    let x01 = |lean: LeanSettings| -> Vec<String> {
        check_target_compat_with(&parse(src), Target::Lean, true, lean)
            .into_iter()
            .filter(|d| d.code == "X01")
            .map(|d| d.message)
            .collect()
    };
    let refused = x01(LeanSettings { nat: false, overflow_panic: true, ..LeanSettings::default() });
    assert_eq!(refused.len(), 1, "{refused:?}");
    assert!(refused[0].contains("`P::put`") && refused[0].contains("`^m_x`"), "{refused:?}");
    assert!(x01(LeanSettings { nat: false, ..LeanSettings::default() }).is_empty());
    assert!(x01(LeanSettings::default()).is_empty());
}

/// A route the default-profile Lean printer cannot lower is X01 at
/// validation, not a codegen panic: value-transfer data that can fail, and a
/// message whose callee can fail through a typed receiver alias.
#[test]
fn x01_lean_route_the_printer_cannot_lower() {
    let pay = r#"
pure fn checked_value(amount: U256, denominator: U256) -> U256 { amount / denominator }
pure fn checked_payload(body: bytes, extra: u8) -> bytes {
    if (255 as u8) + extra > (0 as u8) { body } else { body }
}
entity OrderedSend {
    routes {
        pay(to: address, amount: U256, body: bytes, d: U256, extra: u8) => [
            ~> to with { payload: checked_payload(body, extra), value: checked_value(amount, d) }
        ]
    }
}
"#;
    let shadow = r#"
entity Peer { routes { view echo() -> U256 => [return(1)] } }
entity Other { routes { view echo() -> bool => [return(true)] } }
entity Probe {
    identity peer: Address<Peer>
    routes {
        run(peer: Address<Other>) -> bool => [ let alias = peer; var answer = echo() ~> alias; return(answer) ]
    }
}
"#;
    let x01 = |src: &str, lean: LeanSettings| -> Vec<String> {
        check_target_compat_with(&parse(src), Target::Lean, true, lean)
            .into_iter()
            .filter(|d| d.code == "X01")
            .map(|d| d.message)
            .collect()
    };
    let panic = LeanSettings { nat: false, overflow_panic: true, ..LeanSettings::default() };
    let msgs = x01(pay, panic);
    assert!(msgs.iter().any(|m| m.starts_with("`OrderedSend::pay`: the route has no Lean lowering")), "{msgs:?}");
    let msgs = x01(shadow, LeanSettings::default());
    assert!(msgs.iter().any(|m| m.starts_with("`Probe::run`: the route has no Lean lowering")), "{msgs:?}");
}

fn l19_messages(lean: LeanSettings) -> Vec<String> {
    check_target_compat_with(&parse(L19_SRC), Target::Lean, true, lean)
        .into_iter()
        .filter(|d| d.code == "L19")
        .inspect(|d| assert_eq!(d.severity, Severity::Error))
        .map(|d| d.message)
        .collect()
}

#[test]
fn l19_refuses_failing_specification_expressions_under_bitvec_numerics() {
    for lean in [
        LeanSettings { nat: false, ..LeanSettings::default() },
        LeanSettings { nat: false, overflow_panic: true, ..LeanSettings::default() },
    ] {
        let msgs = l19_messages(lean);
        for want in [
            "property 'assume div': an `assume` condition",
            "test 'pure in expect': the expected value of 'm_x'",
            "test 'narrowing argument': the expected value of 'm_x'",
            "invariant 'inv': an `assume` condition",
            "invariant 'inv': a `skip if` condition",
            "invariant 'inv': a `check`",
            "invariant 'inv': `track` binding 'start'",
            "invariant 'inv' derived 'ratio': the result",
        ] {
            assert!(msgs.iter().any(|m| m.starts_with(want)), "{lean:?} missing {want}: {msgs:#?}");
        }
        assert!(!msgs.iter().any(|m| m.contains("'constant divisors'")), "{msgs:#?}");
    }
}

#[test]
fn l19_is_silent_under_nat_numerics_and_the_predictable_profile() {
    assert_eq!(l19_messages(LeanSettings::default()), Vec::<String>::new());
    assert_eq!(
        l19_messages(LeanSettings { predictable: true, nat: false, ..LeanSettings::default() }),
        Vec::<String>::new()
    );
}

#[test]
fn l19_counts_checked_arithmetic_only_under_overflow_panic() {
    let src = r#"
entity T {
    routes {
        #[factory_only] constructor() => []
        put(v: u64) => []
    }
    m_x: u64 { in put(v) => v }
}
test "sum" for T {
    call put(m_x + 1)
}
"#;
    let l19 = |lean| {
        check_target_compat_with(&parse(src), Target::Lean, true, lean)
            .into_iter()
            .filter(|d| d.code == "L19")
            .count()
    };
    assert_eq!(l19(LeanSettings { nat: false, ..LeanSettings::default() }), 0);
    assert_eq!(l19(LeanSettings { nat: false, overflow_panic: true, ..LeanSettings::default() }), 1);
}

/// A `pow` that may not fit is a failure under `overflow-panic` only: L19 where
/// a specification or a member default evaluates it, and a route whose member
/// transform holds it can panic (no L5). Literals that fit cannot fail.
#[test]
fn a_power_that_may_not_fit_fails_only_under_overflow_panic() {
    let codes = |default: &str, step: &str, lean| {
        let src = format!(
            r#"
entity T {{
    routes {{
        #[factory_only] constructor() => []
        word(v: U256) => []
        narrow(v: u8) => []
    }}
    m_x: U256 = {default} {{ in word(v) => std::math::pow(v, 3) }}
    m_y: u8 {{ in narrow(v) => std::math::pow(v, 3) }}
}}
test "t" for T {{
{step}
}}
"#
        );
        check_target_compat_with(&parse(&src), Target::Lean, true, lean)
            .into_iter()
            .filter(|d| d.severity == Severity::Error)
            .map(|d| d.code)
            .collect::<Vec<_>>()
    };
    let nat = LeanSettings::default();
    let wrap = LeanSettings { nat: false, ..nat };
    let panic = LeanSettings { overflow_panic: true, ..wrap };
    let panics = |route: &str| format!("    call {route}(200)\n    expect panic 0x11");
    let fits = "std::math::pow(10, 18)";
    for lean in [nat, wrap] {
        assert_eq!(codes(fits, &panics("word"), lean), ["L5"], "{lean:?}");
        assert_eq!(codes(fits, &panics("narrow"), lean), ["L5"], "{lean:?}");
        assert!(codes("std::math::pow(2, 256)", "    call word(std::math::pow(2, 256))", lean).is_empty(), "{lean:?}");
    }
    assert!(codes(fits, &panics("word"), panic).is_empty());
    assert!(codes(fits, &panics("narrow"), panic).is_empty());
    assert!(codes("0", &format!("    call word({fits})"), panic).is_empty());
    assert_eq!(codes("std::math::pow(2, 256)", "    call word(1)", panic), ["L19"]);
    assert_eq!(codes("0", "    call word(std::math::pow(2, 256))", panic), ["L19"]);
}

/// A bare number handed to `abs` / `sign` takes the sign its minus or its
/// destination gives it, wherever the call stands.
#[test]
fn a_bare_number_picks_the_abs_or_sign_overload() {
    let errors = |ty: &str, call: &str| {
        let src = format!(
            r#"
pure fn f() -> {ty} {{ std::math::{call} }}
entity T {{
    routes {{
        #[factory_only] constructor() => []
        go() => []
    }}
    m_x: {ty} = std::math::{call} {{ in go() => std::math::{call} }}
}}
"#
        );
        let program = parse(&src);
        validate(&program)
            .into_iter()
            .chain(check_target_compat(&program, Target::Evm, true))
            .filter(|d| d.severity == Severity::Error)
            .map(|d| (d.code.to_string(), d.message.clone()))
            .collect::<Vec<_>>()
    };
    for (ty, call) in [
        ("int256", "abs(-5)"),
        ("i256", "abs(-5 as i256)"),
        ("int256", "abs(5)"),
        ("i8", "abs(-5)"),
        ("i8", "abs(5)"),
        ("U256", "abs(5)"),
        ("int256", "sign(-5)"),
        ("int256", "sign(5)"),
        ("i8", "sign(-5)"),
    ] {
        assert_eq!(errors(ty, call), [], "{call} -> {ty}");
    }
    let refused = errors("U256", "abs(-5)");
    assert!(!refused.is_empty());
    for (code, message) in refused {
        assert_eq!(code, "Y01");
        assert!(message.contains("expected `U256`, found `i256`"), "{message}");
    }
}

/// `abs` of an `int256` that may be the smallest value fails under
/// `overflow-panic` only; an operand that cannot be it never fails.
#[test]
fn an_abs_that_may_not_fit_fails_only_under_overflow_panic() {
    let codes = |default: &str, lean| {
        let src = format!(
            r#"
entity T {{
    routes {{
        #[factory_only] constructor() => []
        put(v: int256) => []
    }}
    m_x: int256 = {default} {{ in put(v) => std::math::abs(v) }}
}}
test "t" for T {{
    call put(5)
    expect panic 0x11
}}
"#
        );
        check_target_compat_with(&parse(&src), Target::Lean, true, lean)
            .into_iter()
            .filter(|d| d.severity == Severity::Error)
            .map(|d| d.code)
            .collect::<Vec<_>>()
    };
    let fits = "std::math::abs(-5 as int256)";
    let smallest = format!("std::math::abs(-0x8{} as int256)", "0".repeat(63));
    let wrap = LeanSettings { nat: false, ..LeanSettings::default() };
    let panic = LeanSettings { overflow_panic: true, ..wrap };
    assert_eq!(codes(fits, wrap), ["L5"]);
    assert_eq!(codes(&smallest, wrap), ["L5"]);
    assert!(codes(fits, panic).is_empty());
    assert_eq!(codes(&smallest, panic), ["L19"]);
}

#[test]
fn l5_attributes_expect_throw_after_deploy_to_the_deployed_init_route() {
    let src = r#"
entity Gate {
    routes {
        #[factory_only] constructor(v: u64) where v < 100 : throw 7 => []
        get() -> u64 => [ return(m_v) ]
    }
    m_v: u64 { in constructor(v) => v }
}
entity Box {
    routes {
        #[factory_only] constructor() => []
        ping() => []
    }
}
test "a deploy after a call" for Box {
    call ping()
    deploy g = Gate(300)
    expect throw 7
}
test "a peer call that cannot fail" for Box {
    deploy g = Gate(3)
    call g.get()
    expect throw 7
}
test "a deploy of a total peer" for Gate {
    deploy b = Box()
    expect throw 7
}
"#;
    let l5: Vec<String> = check_target_compat(&parse(src), Target::Lean, true)
        .into_iter()
        .filter(|d| d.code == "L5")
        .map(|d| d.message)
        .collect();
    assert_eq!(l5.len(), 2, "{l5:#?}");
    assert!(l5.iter().any(|m| m.contains("'a peer call that cannot fail'") && m.contains("route 'get'")), "{l5:#?}");
    assert!(l5.iter().any(|m| m.contains("'a deploy of a total peer'") && m.contains("route 'constructor'")), "{l5:#?}");
}

#[test]
fn l5_follows_the_numerics_that_make_a_route_fail() {
    let src = r#"
entity T {
    routes {
        #[factory_only] constructor() => []
        add(v: u64) => []
        split(v: u64) => []
    }
    m_x: u64 {
        in add(v) => m_x + v
        in split(v) => m_x / v
    }
}
test "add overflows" for T {
    call add(1)
    expect panic 0x11
}
test "split divides by zero" for T {
    call split(0)
    expect panic 0x12
}
"#;
    let l5 = |lean| -> Vec<String> {
        check_target_compat_with(&parse(src), Target::Lean, true, lean)
            .into_iter()
            .filter(|d| d.code == "L5")
            .map(|d| d.message)
            .collect()
    };
    let add = |m: &String| m.contains("'add overflows'");
    let split = |m: &String| m.contains("'split divides by zero'");

    let nat = l5(LeanSettings::default());
    assert!(nat.iter().any(add) && nat.iter().any(split), "{nat:#?}");

    let wrap = l5(LeanSettings { nat: false, ..LeanSettings::default() });
    assert!(wrap.iter().any(add) && !wrap.iter().any(split), "{wrap:#?}");

    let panic = l5(LeanSettings { nat: false, overflow_panic: true, ..LeanSettings::default() });
    assert_eq!(panic, Vec::<String>::new());
}

// ===================================================================
// V78: storage maps are not values (C38)
// ===================================================================

#[test]
fn v78_refuses_a_storage_map_used_as_a_value_on_evm_and_lean_only() {
    let refused = |body: &str| {
        format!(
            "extern entity T {{ route take(n: U256); }}
            entity A {{
                m_b: HashMap<address, U256> {{ in set(k) => m_b.insert(k, 1) }}
                m_n: HashMap<address, HashMap<address, U256>> {{}}
                m_t: Address<T> {{}}
                routes {{
                    set(k: address) => []
                    f(k: address) -> U256 => [ {body} ]
                }}
            }}"
        )
    };
    for body in [
        "let y = m_b; return(y[k])",
        "let x = m_b.insert(k, 2); return(x[k])",
        "let inner = m_n[k]; return(inner[k])",
    ] {
        let src = refused(body);
        for target in [Target::Evm, Target::Lean] {
            let v78 = target_errors(&src, target).iter().filter(|c| **c == "V78").count();
            assert_eq!(v78, 1, "{target:?} `{body}`");
        }
        assert!(!target_errors(&src, Target::AckiNacki).contains(&"V78"), "`{body}`");
    }
    let src = "pure fn get(m: HashMap<address, U256>, k: address) -> U256 { m[k] }
        entity A {
            m_b: HashMap<address, U256> { in set(k) => m_b.insert(k, 1) }
            m_n: HashMap<address, HashMap<address, U256>> {}
            routes {
                set(k: address) => []
                view f(k: address) -> U256 => [
                    let a = if m_n[k].exists(k) { m_n[k][k] } else { 0 };
                    return(a + m_b[k] + get(m_b, k))
                ]
                view g(m_b: U256) -> U256 => [ let x = m_b; return(x) ]
            }
        }";
    for target in [Target::Evm, Target::Lean] {
        assert!(!target_errors(src, target).contains(&"V78"), "{target:?}");
    }
}

#[test]
fn v78_refuses_pure_fn_maps_without_a_storage_origin() {
    let host = "entity A {
            m_b: HashMap<address, U256> { in set(k) => m_b.insert(k, 1) }
            routes { set(k: address) => [] }
        }";
    for pf in [
        "pure fn f(o: Option<HashMap<address, U256>>) -> U256 { 0 }",
        "pure fn f(m: HashMap<address, U256>) -> (HashMap<address, U256>, U256) { (m, 0) }",
        "pure fn f(k: address) -> HashMap<address, U256> { {}.insert(k, 1) }",
        "pure fn f(m: HashMap<address, U256>, k: address) -> HashMap<address, U256> { m.insert(k, 1) }",
        "pure fn f(m: HashMap<address, U256>, k: address) -> U256 { let y = m; y[k] }",
    ] {
        let src = format!("{pf}\n{host}");
        for target in [Target::Evm, Target::Lean] {
            assert!(target_errors(&src, target).contains(&"V78"), "{target:?} `{pf}`");
        }
        assert!(!target_errors(&src, Target::AckiNacki).contains(&"V78"), "`{pf}`");
    }
    for pf in [
        "pure fn f(m: HashMap<address, HashMap<address, U256>>, k: address) -> HashMap<address, U256> { m[k] }",
        "pure fn f(m: HashMap<address, U256>, d: HashMap<address, U256>, c: bool) -> HashMap<address, U256> { if c { m } else { d } }",
        "pure fn f(m: HashMap<address, HashMap<address, U256>>, k: address) -> bool { m.exists(k) && m[k].exists(k) }",
    ] {
        let src = format!("{pf}\n{host}");
        for target in [Target::Evm, Target::Lean] {
            assert!(!target_errors(&src, target).contains(&"V78"), "{target:?} `{pf}`");
        }
    }
}

const TEMPORAL_ACTION_SRC: &str = r#"
entity E {
    routes {
        #[factory_only]
        constructor() => []
        bump() -> u64 => [
            return(^m_a)
        ]
    }
    m_a: u64 {
        in constructor() => 0
        in bump() => m_a + 1
    }
}
"#;

#[test]
fn temporal_reads_in_route_actions_are_evm_and_default_lean_only() {
    let src = TEMPORAL_ACTION_SRC;
    assert!(!errors(src).contains(&"V43"));
    for target in [Target::Evm, Target::Lean] {
        let codes = target_errors(src, target);
        assert!(!codes.iter().any(|c| ["V43", "V79", "L20"].contains(c)), "{target:?}: {codes:?}");
    }
    let acki = target_errors(src, Target::AckiNacki);
    assert!(acki.contains(&"V79"), "{acki:?}");
    let predictable = LeanSettings { predictable: true, nat: false, ..LeanSettings::default() };
    let diags = check_target_compat_with(&parse(src), Target::Lean, true, predictable);
    let l20: Vec<&Diagnostic> = diags.iter().filter(|d| d.code == "L20").collect();
    assert_eq!(l20.len(), 1, "{diags:?}");
    assert!(l20[0].message.contains("^m_a") && l20[0].message.contains("predictable"), "{}", l20[0].message);
    let guard = src.replace("bump() -> u64 =>", "bump() -> u64 where (^m_a > 0) : throw 1 =>");
    assert!(errors(&guard).contains(&"V43"));
}

/// P11b-6e-2: specification expressions follow the route type rules, against
/// the type their position fixes, on EVM and Lean.
#[test]
fn specification_expressions_are_type_checked() {
    let src = r#"
entity C {
    routes {
        #[factory_only] constructor() => []
        set(v: u64) => []
        view get() -> u64 => [ return(m_v) ]
    }
    m_v: u64 { in constructor() => 0 in set(v) => v }
}
test "bool argument" for C {
    call set(true)
}
test "string expectation" for C {
    call set(5)
    call get()
    expect return "five"
}
test "state value too wide" for C {
    call set(5)
    expect state { m_v: 1 << 70 }
}
test "well typed" for C {
    let x = 7
    call set(x)
    call get()
    expect return x
    expect state { m_v: 7 }
}
"#;
    for target in [Target::Evm, Target::Lean] {
        let program = parse(src);
        let mut diags = validate(&program);
        diags.extend(check_target_compat(&program, target, true));
        let y01: Vec<String> = diags.iter().filter(|d| d.code == "Y01").map(|d| d.message.clone()).collect();
        assert_eq!(y01.len(), 3, "{target:?}: {y01:?}");
        for name in ["bool argument", "string expectation", "state value too wide"] {
            assert!(y01.iter().any(|m| m.contains(&format!("test \"{name}\""))), "{target:?}: {name}: {y01:?}");
        }
        assert!(!y01.iter().any(|m| m.contains("well typed")), "{y01:?}");
    }
    // Each error points at its expression, `expect return` values included
    // (diagnostics map the span to a line only for a registered source file).
    let errors = cambrian_transpiler::ir::checked::check_specs(&parse(src), cambrian_transpiler::target::Domain::Evm).errors;
    assert_eq!(errors.len(), 3, "{errors:?}");
    assert!(errors.iter().all(|e| e.span.is_some()), "an error without a span: {errors:?}");
}

/// P11b-6e-2: invariant checks call the subject's routes by name, peer routes
/// and `derived` queries with their declared types, and read peers' members.
#[test]
fn invariant_checks_type_route_calls_queries_and_peer_reads() {
    let ok = r#"
entity T {
    routes {
        #[factory_only] constructor() => []
        mint(n: U256) => []
        view totalSupply() -> U256 => [ return(m_total) ]
    }
    m_total: U256 { in constructor() => 0 in mint(n) => m_total + n }
}
invariant "supply" for T {
    derived capped() -> bool { return(m_total <= 1000) }
    action mint(n: U256) { bound n in 0..10 }
    check totalSupply() == m_total
    check capped()
}
"#;
    assert!(evm_all_codes(ok).is_empty(), "{:?}", evm_all_codes(ok));
    let bad = ok.replace("check totalSupply() == m_total", "check totalSupply() == true");
    assert!(evm_all_codes(&bad).iter().any(|c| c == "Y01" || c == "Y03"), "{:?}", evm_all_codes(&bad));
}

/// P11b-6e-3: the Foundry harness reads a member through its public getter, so
/// a whole `Vec` member has no form in a test contract (X01 on EVM), and neither
/// does an element: the array is internal, only `<v>Length()` is public (an
/// element used to print as a getter `m_xs(0)` that solc rejects). Its length
/// has a form. Lean reads the state directly and accepts all three.
#[test]
fn whole_collection_members_have_no_test_contract_form() {
    let src = |e: &str| {
        format!(
            r#"
entity C {{
    routes {{
        #[factory_only] constructor() => []
        view first() -> U256 => [ return(m_xs[0]) ]
    }}
    m_xs: Vec<U256> {{ in constructor() => array(5) }}
}}
test "t" for C {{
    call first()
    let all = {e}
}}
"#
        )
    };
    let x01 = |target: Target, e: &str| {
        let program = parse(&src(e));
        let mut diags = validate(&program);
        diags.extend(check_target_compat(&program, target, true));
        diags.into_iter().filter(|d| d.code == "X01").map(|d| d.message).collect::<Vec<_>>()
    };
    let whole = x01(Target::Evm, "m_xs");
    assert!(whole.iter().any(|m| m.contains("test \"t\"") && m.contains("test contract")), "{whole:?}");
    assert!(x01(Target::Evm, "m_xs.len()").is_empty());
    let element = x01(Target::Evm, "m_xs[0]");
    assert!(element.iter().any(|m| m.contains("an element of a `Vec` member")), "{element:?}");
    assert!(x01(Target::Lean, "m_xs").is_empty());
    assert!(x01(Target::Lean, "m_xs[0]").is_empty());
}

/// P11b-6e-3d: a test step hosts no statements, so a value whose operands need
/// evaluation-order temporaries (two fallible calls under one operator) is X01
/// on Solidity; one fallible call, and Lean, are fine.
#[test]
fn test_positions_needing_ordered_temporaries_are_x01_outside_hosting_steps() {
    let src = |e: &str| {
        format!(
            r#"
pure fn dec(x: u64) -> u64 {{ x - 1 }}
entity C {{
    routes {{
        #[factory_only] constructor() => []
        get(v: u64) -> u64 => [ return(v) ]
    }}
    m: u64 {{ in constructor() => 0 }}
}}
test "t" for C {{
    call get(4)
    expect return {e}
}}
"#
        )
    };
    let x01 = |target: Target, e: &str| {
        let program = parse(&src(e));
        let mut diags = validate(&program);
        diags.extend(check_target_compat(&program, target, true));
        diags.into_iter().filter(|d| d.code == "X01").map(|d| d.message).collect::<Vec<_>>()
    };
    // `expect return` hosts its statements after the call (group-A gap).
    assert!(x01(Target::Evm, "dec(4) + dec(4)").is_empty());
    assert!(x01(Target::Evm, "dec(4) + 1").is_empty());
    assert!(x01(Target::Lean, "dec(4) + dec(4)").is_empty());
    // An `expect` predicate and a `let` value host the statements (owner
    // decision, P11b-6f): the same value there is accepted.
    let hosted = |step: &str| {
        let program = parse(&format!(
            r#"
pure fn dec(x: u64) -> u64 {{ x - 1 }}
entity C {{
    routes {{
        #[factory_only] constructor() => []
        get(v: u64) -> u64 => [ return(v) ]
    }}
    m: u64 {{ in constructor() => 0 }}
}}
test "t" for C {{
    call get(4)
    {step}
}}
"#
        ));
        let mut diags = validate(&program);
        diags.extend(check_target_compat(&program, Target::Evm, true));
        diags.into_iter().filter(|d| d.code == "X01").map(|d| d.message).collect::<Vec<_>>()
    };
    assert!(hosted("expect result + 2 == dec(4) + dec(4)").is_empty());
    assert!(hosted("let z = dec(4) + dec(4)\n    expect z == 6").is_empty());
    // A context pin still has no host.
    let ctx = hosted("msg { value: dec(4) + dec(4) }\n    call get(1)");
    assert!(ctx.iter().any(|m| m.contains("evaluation-order statements")), "{ctx:?}");
}

/// P11b-6e-3d: `expect effects`, `expect throw` arguments, map-literal pins and
/// `trace::` reads are typed; a mistyped one is a Y error, not a silent print.
#[test]
fn effects_throw_map_pins_and_trace_are_type_checked() {
    let program = parse(
        r#"
error TooMany(limit: u64, got: u64);
entity Peer {
    routes {
        #[factory_only] constructor() => []
        hit(n: u64) => []
    }
    m_hits: u64 { in constructor() => 0 in hit(n) => m_hits + n }
}
entity C {
    routes {
        #[factory_only] constructor() => []
        poke(n: u64) => [ hit(n) ~> Peer.address() ]
        cap(n: u64) where n < 10 : throw TooMany(10, n) => []
        put(k: address, v: u64) => []
    }
    m_bal: HashMap<address, u64> { in constructor() => HashMap::new() in put(k, v) => m_bal.update(k, v) }
}
test "effects" for C {
    deploy peer = Peer()
    call poke(5)
    expect effects [hit(true) ~> Peer.address()]
}
test "throw" for C {
    call cap(11)
    expect throw TooMany(10, true)
}
test "pins" for C with { m_bal: { K => true } } {
    let K = 0x0000000000000000000000000000000000000001
    call put(K, 1)
}
invariant "trace" for C {
    action put(k: address, v: u64) {}
    check trace::count(put) == true
}
"#,
    );
    let mut diags = validate(&program);
    diags.extend(check_target_compat(&program, Target::Evm, true));
    let errs: Vec<String> = diags.iter().filter(|d| d.code.starts_with('Y')).map(|d| d.message.clone()).collect();
    for owner in ["test \"effects\"", "test \"throw\"", "test \"pins\"", "invariant \"trace\""] {
        assert!(errs.iter().any(|m| m.starts_with(owner)), "{owner}: {errs:?}");
    }
}

/// P11b-6e-4: a specification position the Lean frame cannot print is X01 on
/// Lean (it used to print a build-breaking `Cambrian.Unsupported`): a
/// `trace::` read in a multi-instance invariant has no accumulator.
#[test]
fn lean_multi_instance_trace_read_is_x01() {
    let program = parse(
        r#"
entity V {
    routes {
        #[factory_only] constructor() => []
        put(n: U256) => []
    }
    m_b: U256 { in constructor() => 0 in put(n) => n }
}
invariant "dual" for { a: V, b: V } {
    action a.put(n: U256) {}
    check trace::length <= 64
}
"#,
    );
    let mut diags = validate(&program);
    diags.extend(check_target_compat(&program, Target::Lean, true));
    assert!(
        diags.iter().any(|d| d.code == "X01" && d.message.contains("invariant \"dual\"") && d.message.contains("Lean")),
        "{diags:?}"
    );
}

#[test]
/// `evm::encodeCall` (P12a) takes a `u32` selector and values whose
/// `abi.encode` both targets model byte for byte; anything else is refused on
/// both, and the frozen predictable Lean profile refuses the call (L16).
fn encode_call_types_its_selector_and_arguments() {
    let src = r#"record Pair { a: u64, b: address }
enum Kind { Small, Large }
pure fn ok(p: Pair, xs: Vec<i32>, s: String, raw: bytes32, data: bytes) -> bytes {
    evm::encodeCall(0x01020304 as u32, p, xs, s, raw, data, true)
}
pure fn bare() -> bytes { evm::encodeCall(7) }
pure fn wide(sel: U256) -> bytes { evm::encodeCall(sel) }
pure fn kind(k: Kind) -> bytes { evm::encodeCall(1, k) }
pure fn maybe(x: Option<u64>) -> bytes { evm::encodeCall(1, x) }
pure fn short(x: bytes4) -> bytes { evm::encodeCall(1, x) }
entity E { routes { #[factory_only] constructor() => [] } }
"#;
    for target in [Target::Evm, Target::Lean] {
        let d = check_target_compat(&parse(src), target, true);
        let errors: Vec<_> = d.iter().filter(|d| d.severity == Severity::Error).collect();
        let has = |f: &str| errors.iter().any(|d| d.code == "Y01" && d.message.starts_with(&format!("`{f}`:")));
        for f in ["wide", "kind", "maybe", "short"] {
            assert!(has(f), "{target:?} {f}: {errors:#?}");
        }
        assert!(!errors.iter().any(|d| d.message.starts_with("`ok`:") || d.message.starts_with("`bare`:")), "{target:?}: {errors:#?}");
    }
    let predictable = LeanSettings { predictable: true, nat: false, ..LeanSettings::default() };
    let d = check_target_compat_with(&parse(src), Target::Lean, true, predictable);
    assert!(d.iter().any(|d| d.code == "L16" && d.message.contains("encodeCall")), "{d:#?}");
}

// ---------------------------------------------------------------------------
// E33: a source name the EVM output already declares
// ---------------------------------------------------------------------------

fn e33(src: &str, target: Target) -> Vec<String> {
    cambrian_transpiler::validate::validate_evm_names(None, &parse(src), target)
        .into_iter()
        .map(|d| {
            assert_eq!(d.code, "E33");
            d.message
        })
        .collect()
}

const E33_BASE: &str = r#"
entity Store {
    routes {
        #[factory_only] constructor() => []
        put(k: u64) => []
    }
    m_data: HashMap<u64, u64> { in put(k) => m_data.insert(k, 1) }
    m_items: Vec<u64> { in put(k) => m_items.push(k) }
}
"#;

#[test]
fn e33_ordinary_names_pass_on_every_target() {
    assert_eq!(e33(E33_BASE, Target::Evm), Vec::<String>::new());
    let named = format!("{E33_BASE}\nentity Factory {{ routes {{ #[factory_only] constructor() => [] }} }}");
    assert_eq!(e33(&named, Target::Evm), Vec::<String>::new());
    let clash = E33_BASE.replace("put(k: u64) => []", "put(k: u64) => []\n        _factory() => []");
    assert_eq!(e33(&clash, Target::Lean), Vec::<String>::new(), "Lean declares no such names");
}

#[test]
fn e33_refuses_file_scope_framework_names() {
    for (decl, needle) in [
        ("entity CambrianFactory { routes { #[factory_only] constructor() => [] } }", "entity `CambrianFactory`"),
        ("record ICambrianFactory { x: u64 }", "record `ICambrianFactory`"),
        ("record __CamProxy_Store { x: u64 }", "names starting with `__Cam`"),
        ("record Vm { x: u64 }", "forge-std"),
        ("pure fn console(x: u64) -> u64 { x }", "forge-std"),
        ("record IStore { x: u64 }", "the interface of entity `Store`"),
        ("record StoreTest { x: u64 }", "the generated test contract of entity `Store`"),
        ("record Receipt { x: u64 }\ntest \"t\" for Store { call put(1) }", "forge-std's `Test`"),
        ("entity Chain { routes { #[factory_only] constructor() => [] } }\ntest \"t\" for Store { call put(1) }", "forge-std's `Test`"),
    ] {
        let msgs = e33(&format!("{E33_BASE}\n{decl}"), Target::Evm);
        assert!(msgs.len() == 1 && msgs[0].contains(needle), "{decl}: {msgs:?}");
    }
    // forge-std's `Test` types only meet source types in test contracts.
    let msgs = e33(&format!("{E33_BASE}\nrecord Receipt {{ x: u64 }}"), Target::Evm);
    assert!(msgs.is_empty(), "{msgs:?}");
}

#[test]
fn e33_refuses_contract_scope_framework_names() {
    for (from, to, needle) in [
        ("put(k: u64) => []", "put(k: u64) => []\n        _factory() => []", "route `Store._factory`"),
        ("put(k: u64) => []", "put(k: u64) => []\n        _cam_wire() => []", "names starting with `_cam_`"),
        ("m_items: Vec<u64>", "_initialized: u64 {}\n    m_items: Vec<u64>", "its initialization flag"),
        ("m_items: Vec<u64>", "m_data_exists: u64 {}\n    m_items: Vec<u64>", "map member `m_data`"),
        ("m_items: Vec<u64>", "m_data_keys_index: u64 {}\n    m_items: Vec<u64>", "map member `m_data`"),
        ("put(k: u64) => []", "put(k: u64) => []\n        view m_itemsLength() -> u64 => [return(0)]", "`Vec` member `m_items`"),
    ] {
        let msgs = e33(&E33_BASE.replace(from, to), Target::Evm);
        assert!(msgs.len() == 1 && msgs[0].contains(needle), "{to}: {msgs:?}");
    }
}

/// A compiler-prefixed parameter shadows the compiler's helper or temporary of
/// that name inside the function. At file scope the name is the source's own
/// (the S1 hygiene fixtures run a library `__cam_const_Token` and a pure fn
/// `_cam_sum_uint64`).
#[test]
fn e33_refuses_compiler_prefixed_parameters() {
    for (src, needle) in [
        (E33_BASE.replace("put(k: u64)", "put(_cam_tmp0: u64)").replace("in put(k)", "in put(_cam_tmp0)").replace("insert(k, 1)", "insert(_cam_tmp0, 1)").replace("push(k)", "push(_cam_tmp0)"),
            "parameter `_cam_tmp0` of route `Store.put`"),
        (format!("{E33_BASE}\npure fn twice(__cam_x: u64) -> u64 {{ __cam_x * 2 }}"), "parameter `__cam_x` of pure fn `twice`"),
    ] {
        let msgs = e33(&src, Target::Evm);
        assert!(msgs.len() == 1 && msgs[0].contains(needle), "{needle}: {msgs:?}");
    }
    let file_scope = format!("{E33_BASE}\npure fn _cam_twice(x: u64) -> u64 {{ x * 2 }}");
    assert_eq!(e33(&file_scope, Target::Evm), Vec::<String>::new());
}

/// `initialize` is the generated function that applies non-identity
/// constructor arguments; without such arguments there is none.
#[test]
fn e33_reserves_initialize_only_when_it_is_generated() {
    let route = E33_BASE.replace("put(k: u64) => []", "put(k: u64) => []\n        initialize() => []");
    assert_eq!(e33(&route, Target::Evm), Vec::<String>::new());
    let with_args = route.replace("constructor() => []", "constructor(seed: u64) => []");
    let msgs = e33(&with_args, Target::Evm);
    assert!(msgs.len() == 1 && msgs[0].contains("route `Store.initialize`"), "{msgs:?}");
}

/// The hardening branch renamed the framework's declaration for these
/// sources (`solidity-framework-hygiene`, `solidity-map-member-hygiene`,
/// `factory-generated-names`, `vm-import-hygiene`, `wave8-record-positions`,
/// `foundry_effect_values/unaccepted-internal-chain`); land refuses them.
#[test]
fn e33_refuses_the_hardening_framework_name_fixtures() {
    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/evm_name_hygiene/refused");
    for (file, needle) in [
        ("factory_entity.cam", "entity `CambrianFactory`"),
        ("framework_member.cam", "member `Probe._factory`"),
        ("framework_members.cam", "`_initialized`"),
        ("map_companion.cam", "member `D.m_data_exists`"),
        ("forge_std_name.cam", "entity `VmSafe`"),
        ("forge_std_receipt.cam", "record `Receipt`"),
        ("forge_std_chain.cam", "entity `Chain`"),
    ] {
        let src = std::fs::read_to_string(dir.join(file)).unwrap();
        let msgs = e33(&src, Target::Evm);
        assert!(msgs.iter().any(|m| m.contains(needle)), "{file}: {msgs:?}");
    }
}

// ---------------------------------------------------------------------------
// E20: a program alias whose target an entity shadows
// ---------------------------------------------------------------------------

/// Inside `Probe` the EVM output names the entity's own `Envelope`; a program
/// alias of the program's `Envelope` used there cannot be told apart.
#[test]
fn e20_refuses_a_program_alias_the_entity_shadows() {
    let src = r#"
record Envelope { a: u64 }
type EnvelopeInput = Envelope
entity Probe {
    record Envelope { b: bool }
    routes {
        #[factory_only] constructor() => []
        put(e: EnvelopeInput) => []
    }
    m: u64 { in constructor() => 0 in put(e) => e.a }
}
"#;
    let d = check_target_compat(&parse(src), Target::Evm, true);
    assert!(
        d.iter().any(|d| d.code == "E20" && d.message.contains("`EnvelopeInput`") && d.message.contains("shadows")),
        "{d:#?}"
    );
    // Without the shadowing record the alias is fine.
    let plain = src.replace("    record Envelope { b: bool }\n", "");
    let d = check_target_compat(&parse(&plain), Target::Evm, true);
    assert!(!d.iter().any(|d| d.code == "E20"), "{d:#?}");
}

// ---------------------------------------------------------------------------
// E07: fused chains ending in `collect`, and ranges as a chain's source
// ---------------------------------------------------------------------------

/// `xs.iter().map(f).collect()` and `(lo..hi).iter().fold(..)` lower through
/// the checked printer; a closure or range anywhere else is still E07.
#[test]
fn e07_admits_collect_chains_and_range_sources() {
    let src = |body: &str| format!(
        "pure fn f(xs: Vec<u64>, n: u64) -> Vec<u64> {{ {body} }}\n\
         entity A {{ routes {{ #[factory_only] constructor() => [] }} m: u64 {{}} }}"
    );
    for body in [
        "xs.iter().map(|x| x * 2).collect()",
        "xs.iter().filter(|x| x > 1).collect()",
        "(0..n).iter().collect()",
        "array((0..n).iter().fold(0 as u64, |a, i| a + i))",
    ] {
        let d = check_target_compat(&parse(&src(body)), Target::Evm, true);
        assert!(!d.iter().any(|d| d.code == "E07" && d.severity == Severity::Error), "{body}: {d:#?}");
    }
    let d = check_target_compat(&parse(&src("{ let r = 0..n; xs }")), Target::Evm, true);
    assert!(d.iter().any(|d| d.code == "E07"), "{d:#?}");
}

// ===================================================================
// V81: a sender in force for the subject's first init call (EVM domain)
// ===================================================================

const V81_TOKEN: &str = r#"
entity Token {
    routes {
        constructor(owner: address, supply: u64) => []
        transfer(to: address, n: u64) => []
    }
    m_supply: u64 { in constructor(_, supply) => supply }
}
"#;

fn v81_codes(body: &str, target: Target, lean: cambrian_transpiler::validate::LeanSettings) -> usize {
    let src = format!("{V81_TOKEN}\ntest \"t\" for Token {{\n{body}\n}}\n");
    let prog = parse(&src);
    cambrian_transpiler::validate::check_target_compat_with(&prog, target, true, lean)
        .into_iter()
        .filter(|d| d.code == "V81" && d.severity == Severity::Error)
        .count()
}

fn v81(body: &str) -> usize {
    let lean = cambrian_transpiler::validate::LeanSettings::default();
    let evm = v81_codes(body, Target::Evm, lean);
    assert_eq!(evm, v81_codes(body, Target::Lean, lean), "EVM and Lean disagree on V81");
    evm
}

const ALICE: &str = "0x0000000000000000000000000000000000000000000000000000000000000a11";

#[test]
fn v81_refuses_a_sender_before_the_first_constructor() {
    assert_eq!(v81(&format!("msg {{ sender: {ALICE} }}\ncall constructor({ALICE}, 1000)\ncall transfer({ALICE}, 1)")), 1);
    // The sender stays in force across other steps.
    assert_eq!(v81(&format!("msg {{ sender: {ALICE} }}\nsys {{ now: 5 }}\ncall constructor({ALICE}, 1000)")), 1);
}

#[test]
fn v81_admits_the_sender_after_the_constructor_and_the_guard_test() {
    assert_eq!(v81(&format!("call constructor({ALICE}, 1000)\nmsg {{ sender: {ALICE} }}\ncall transfer({ALICE}, 1)")), 0);
    assert_eq!(
        v81(&format!("msg {{ sender: {ALICE} }}\ncall constructor({ALICE}, 1000)\nexpect throw platform::FactoryUnauthorized")),
        0
    );
    // A later init call is a re-init, not the factory deploy of this body.
    assert_eq!(
        v81(&format!("call constructor({ALICE}, 1000)\nmsg {{ sender: {ALICE} }}\ncall constructor({ALICE}, 1000)\nexpect throw platform::AlreadyInitialized")),
        0
    );
}

#[test]
fn v81_is_off_in_the_lean_predictable_profile_and_off_the_evm_domain() {
    let body = format!("msg {{ sender: {ALICE} }}\ncall constructor({ALICE}, 1000)");
    let predictable = cambrian_transpiler::validate::LeanSettings { predictable: true, overflow_panic: false, nat: false };
    assert_eq!(v81_codes(&body, Target::Lean, predictable), 0);
    assert_eq!(v81_codes(&body, Target::AckiNacki, Default::default()), 0);
}

#[test]
fn v81_follows_deploys_that_are_expected_to_fail() {
    // The first deploy fails, so the second init call is still a deploy.
    assert_eq!(
        v81(&format!("call constructor({ALICE}, 1000)\nexpect throw 11\nmsg {{ sender: {ALICE} }}\ncall constructor({ALICE}, 1000)")),
        1
    );
    assert_eq!(
        v81(&format!("call constructor({ALICE}, 1000)\nexpect throw 11\ncall constructor({ALICE}, 1000)\nmsg {{ sender: {ALICE} }}\ncall transfer({ALICE}, 1)")),
        0
    );
}

// ===================================================================
// T43: a context field a spec step cannot set (EVM domain)
// ===================================================================

#[test]
fn t43_refuses_context_fields_the_harness_cannot_set() {
    let body = |step: &str| format!("{V81_TOKEN}\ntest \"t\" for Token {{\ncall constructor({ALICE}, 1)\n{step}\ncall transfer({ALICE}, 1)\n}}\n");
    let t43 = |step: &str, target: Target| {
        let prog = parse(&body(step));
        cambrian_transpiler::validate::check_target_compat(&prog, target, true)
            .into_iter()
            .filter(|d| d.code == "T43")
            .count()
    };
    for bad in ["msg { createdAt: 1 }", "msg { logicaltime: 1 }", "sys { gasprice: 1 }"] {
        assert_eq!(t43(bad, Target::Evm), 1, "{bad}");
        assert_eq!(t43(bad, Target::Lean), 1, "{bad}");
        assert_eq!(t43(bad, Target::AckiNacki), 0, "{bad}");
    }
    for good in ["sys { chain_id: 7 }", "sys { chainId: 7 }", "sys { number: 7 }", "sys { logicaltime: 7 }", "msg { value: 0 }"] {
        assert_eq!(t43(good, Target::Evm), 0, "{good}");
    }
}

// ===================================================================
// T44: an `expect emit` must be followed by the call it checks
// ===================================================================

#[test]
fn t44_refuses_expect_emit_without_a_following_call() {
    let src = |steps: &str| {
        format!(
            "event Mark(value: U256);\nentity Signal {{\n routes {{\n #[factory_only] constructor() => []\n put(v: U256) => [ emit Mark(v); ]\n }}\n}}\ntest \"t\" for Signal {{\n{steps}\n}}\n"
        )
    };
    let t44 = |steps: &str| errors(&src(steps)).iter().filter(|c| **c == "T44").count();
    let bad = [
        "call constructor()\nexpect emit Mark(7)",
        "call constructor()\ncall put(7)\nexpect emit Mark(7)\nexpect emit Mark(8)",
        "call constructor()\nexpect emit Mark(7)\ndeploy s2 = Signal()\ncall put(7)",
    ];
    for steps in bad {
        assert_eq!(t44(steps), 1, "{steps}");
    }
    let good = [
        "call constructor()\nexpect emit Mark(7)\ncall put(7)",
        "call constructor()\nexpect emit Mark(7)\nexpect emit Mark(8)\nlet x = 1\ncall put(7)",
        "call constructor()\ndeploy s2 = Signal()\nexpect emit Mark(7)\ncall put(7)",
    ];
    for steps in good {
        assert_eq!(t44(steps), 0, "{steps}");
    }
}

// ===================================================================
// T45: an `expect throw` stands with the call it checks
// ===================================================================

#[test]
fn t45_refuses_a_step_between_a_call_and_its_expect_throw() {
    let src = |steps: &str| {
        format!(
            "entity Gate {{\n routes {{\n #[factory_only] constructor() => []\n put(v: U256) where v > 0 : throw 17 => []\n }}\n m_v: U256 {{ in put(v) => v }}\n}}\ntest \"t\" for Gate {{\ncall constructor()\n{steps}\n}}\n"
        )
    };
    let t45 = |steps: &str| errors(&src(steps)).iter().filter(|c| **c == "T45").count();
    for steps in [
        "call put(0)\nlet n: U256 = 8\nexpect throw 17",
        "call put(0)\nexpect state { m_v: 0 }\nlet n: U256 = 8\nexpect throw 17\ncall put(1)",
        "call put(0)\nmsg { sender: 0x0000000000000000000000000000000000000005 }\nexpect throw 17",
        "call put(0)\nsys { now: 5 }\nexpect throw 17",
    ] {
        assert_eq!(t45(steps), 1, "{steps}");
    }
    for steps in [
        "let n: U256 = 0\ncall put(n)\nexpect throw 17",
        "call put(0)\nexpect state { m_v: 0 }\nexpect throw 17\nlet n: U256 = 8\ncall put(n)",
        "call put(1)\nlet n: U256 = 0\ncall put(n)\nexpect throw 17",
    ] {
        assert_eq!(t45(steps), 0, "{steps}");
    }
}

#[test]
fn y02_refuses_a_map_pin_key_bound_after_the_first_call() {
    let y02 = |steps: &str| {
        let src = format!(
            "entity Box {{\n routes {{\n #[factory_only] constructor() => []\n view at(k: U256) -> U256 => [ return(m_d[k]) ]\n }}\n m_d: HashMap<U256, U256> {{}}\n}}\ntest \"t\" for Box with {{ m_d: {{ a => 4 }} }} {{\n{steps}\n}}\n"
        );
        cambrian_transpiler::validate::check_target_compat(&parse(&src), Target::Evm, true)
            .into_iter()
            .filter(|d| d.code == "Y02" && d.message.contains("map key `a`"))
            .count()
    };
    assert_eq!(y02("call at(1)\nlet a: U256 = 1\ncall at(a)"), 1);
    assert_eq!(y02("let a: U256 = 1\ncall at(a)"), 0);
}

// ===================================================================
// Y01: a constant `as` cast that cannot fit its target
// ===================================================================

#[test]
fn y01_refuses_constant_casts_that_cannot_fit() {
    let y01 = |expr: &str| {
        let src = format!(
            "entity E {{\n routes {{ view f() -> U256 => [ let x = {expr}; return(0) ] }}\n}}\n"
        );
        let prog = parse(&src);
        cambrian_transpiler::validate::check_target_compat(&prog, Target::Evm, true)
            .into_iter()
            .filter(|d| d.code == "Y01")
            .count()
    };
    assert!(y01("0x10000000000000000000000000000000000000f00 as address") > 0);
    assert!(y01("300 as u8") > 0);
    assert_eq!(y01("0x0000000000000000000000000000000000000f00 as address"), 0);
    assert_eq!(y01("255 as u8"), 0);
}

// ===================================================================
// V11: `evm::` world reads in a pure route; X01: String / bytes pins
// ===================================================================

#[test]
fn v11_refuses_evm_world_reads_in_pure_routes() {
    for (call, refused) in [
        ("evm::balance(a)", true),
        ("evm::codeSize(a)", true),
        ("evm::keccak256(a)", false),
    ] {
        let src = format!("entity E {{ routes {{ pure probe(a: address) -> U256 => [ return({call}) ] }} }}\n");
        assert_eq!(has_error(&src, "V11"), refused, "{call}");
    }
}

#[test]
fn x01_refuses_string_and_bytes_pins_in_the_foundry_harness() {
    let src = r#"
entity E {
    routes { #[factory_only] constructor() => [] poke() => [] }
    m_flag: bool { in poke() => !m_flag }
    m_data: bytes {}
    m_name: String {}
}
invariant "pins" for E {
    init { m_flag: true, m_data: b"" }
    action poke() { }
    check m_flag || !m_flag
}
test "named" for E with { m_name: "x" } { call poke() }
"#;
    let prog = parse(src);
    let x01: Vec<String> = cambrian_transpiler::validate::check_target_compat(&prog, Target::Evm, true)
        .into_iter()
        .filter(|d| d.code == "X01")
        .map(|d| d.message)
        .collect();
    assert!(x01.iter().any(|m| m.contains("`m_data`")), "{x01:?}");
    assert!(x01.iter().any(|m| m.contains("`m_name`")), "{x01:?}");
    assert!(!x01.iter().any(|m| m.contains("`m_flag`")), "{x01:?}");
}

// ===================================================================
// V23: typed destinations through collections, aliases and branches
// ===================================================================

#[test]
fn v23_sees_typed_elements_aliases_and_branches() {
    let src = r#"
entity Peer {
    identity key: U256
    routes { #[factory_only] constructor() => [] ping(a: u64) => [] }
}
entity Host {
    routes {
        #[factory_only] constructor() => []
        byIndex(targets: Vec<Address<Peer>>) => [ ping(1) ~> targets[0] ]
        aliased(targets: Vec<Address<Peer>>) => [ let peer = targets[0]; ping(1) ~> peer ]
        chosen(targets: Vec<Address<Peer>>, first: bool) => [ let peer = if first { targets[0] } else { targets[1] }; ping(1) ~> peer ]
        mapped(id: u64) => [ ping(1) ~> peers[id] ]
        untyped(to: address) => [ ping(1) ~> to ]
    }
    peers: HashMap<u64, Address<Peer>> {}
}
"#;
    let msgs: Vec<String> = validate(&parse(src)).into_iter().filter(|d| d.code == "V23").map(|d| d.message).collect();
    assert_eq!(msgs.len(), 1, "{msgs:?}");
    assert!(msgs[0].contains("Host.untyped"), "{msgs:?}");
}

// ===================================================================
// X01: a map pin that cannot replace what the constructor wrote
// ===================================================================

#[test]
fn x01_refuses_map_pins_the_harness_cannot_clear() {
    let src = r#"
entity Book {
    routes { #[factory_only] constructor() => [] poke() => [] }
    m_plain: HashMap<u8, u64> { in constructor() => m_plain.insert(9, 90) }
    m_listed: HashMap<u8, u64> { in constructor() => m_listed.insert(9, 90) }
    m_fresh: HashMap<u8, u64> { in constructor() => {} }
    m_pokes: u64 { in poke() => m_pokes + 1 }
}
entity Reader {
    routes { view n(b: Address<Book>) -> U256 => [ return(0) ] }
}
test "pins" for Book with { m_plain: { 1 => 2 }, m_listed: { 1 => 2 }, m_fresh: { 1 => 2 } } { call poke() }
"#;
    // `m_listed` is iterated (a key list exists), `m_plain` is not.
    let src = src.replace("m_pokes: u64 { in poke() => m_pokes + 1 }", "m_pokes: u64 { in poke() => m_pokes + m_listed.keys().len() as u64 }");
    let prog = parse(&src);
    let x01: Vec<String> = cambrian_transpiler::validate::check_target_compat(&prog, Target::Evm, true)
        .into_iter()
        .filter(|d| d.code == "X01")
        .map(|d| d.message)
        .collect();
    assert!(x01.iter().any(|m| m.contains("`m_plain`")), "{x01:?}");
    assert!(!x01.iter().any(|m| m.contains("`m_listed`")), "{x01:?}");
    assert!(!x01.iter().any(|m| m.contains("`m_fresh`")), "{x01:?}");
}

// ===================================================================
// X01: a pin or a forall start state on a member that is not one word
// ===================================================================

/// The harness writes a pin (and a forall sample) as one storage word: a
/// member whose type, through an alias or not, is no word is refused rather
/// than written as an invalid slot.
#[test]
fn x01_refuses_pins_on_non_word_members_through_aliases() {
    for (carrier, pin) in [
        ("bytes", "b\"\""),
        ("String", "\"\""),
        ("Vec<u64>", "array(1)"),
        ("Option<u64>", "some(1)"),
        ("Rec", "recordValue()"),
        ("Mode", "Mode::Empty"),
    ] {
        for (aliased, ty) in [(true, "PinAlias"), (false, carrier)] {
            let src = format!(
                r#"record Rec{{n:u64}} enum Mode{{Empty,Data(u64)}} type PinAlias={carrier}
pure fn recordValue()->Rec{{Rec{{n:1}}}}
entity Owner{{routes{{#[factory_only] constructor()=>[] tick()=>[] view ping()->u64=>[return(7)]}}
    value:{ty}{{}}}}
test "pin" for Owner with{{value:{pin}}}{{call ping() expect return 7}}
invariant "named" for Owner {{ init {{value:*}} action tick(){{}} check true }}
invariant "all" for Owner {{ init {{*}} action tick(){{}} check true }}
"#
            );
            let x01: Vec<String> = check_target_compat(&parse(&src), Target::Evm, true)
                .into_iter()
                .filter(|d| d.code == "X01")
                .map(|d| d.message)
                .collect();
            let what = format!("{carrier} (alias: {aliased})");
            assert!(x01.iter().any(|m| m.starts_with("test \"pin\": the pin `value`")), "{what}: {x01:?}");
            assert!(x01.iter().any(|m| m.contains("invariant \"named\": the forall start state of `Owner.value`")), "{what}: {x01:?}");
            assert!(x01.iter().any(|m| m.contains("invariant \"all\": the forall start state of `Owner.value`")), "{what}: {x01:?}");
        }
    }
    // Word members, directly or through an alias, keep their pins.
    for carrier in ["u64", "Unit", "address", "bool"] {
        let src = format!(
            r#"enum Unit{{A,B}} type PinAlias={carrier}
entity Owner{{routes{{#[factory_only] constructor()=>[] tick()=>[]}} value:PinAlias{{}}}}
invariant "named" for Owner {{ init {{value:*}} action tick(){{}} check true }}
"#
        );
        let x01: Vec<String> = check_target_compat(&parse(&src), Target::Evm, true)
            .into_iter()
            .filter(|d| d.code == "X01")
            .map(|d| d.message)
            .collect();
        assert!(x01.is_empty(), "{carrier}: {x01:?}");
    }
}

/// A `String`-keyed map pin is written at its packed-key slot, unless the map
/// keeps a key list, whose words cannot hold the keys.
#[test]
fn x01_refuses_string_keyed_map_pins_with_a_key_list() {
    let src = r#"
entity Book {
    routes { #[factory_only] constructor() => [] poke() => [] }
    m_plain: HashMap<String, u64> { in constructor() => {} }
    m_listed: HashMap<String, u64> { in constructor() => {} }
    m_pokes: u64 { in poke() => m_pokes + m_listed.keys().len() as u64 }
}
test "pins" for Book with { m_plain: { a => 2 }, m_listed: { a => 2 } } { let a: String = "a" call poke() }
"#;
    let x01: Vec<String> = check_target_compat(&parse(src), Target::Evm, true)
        .into_iter()
        .filter(|d| d.code == "X01")
        .map(|d| d.message)
        .collect();
    assert!(x01.iter().any(|m| m.contains("`m_listed`") && m.contains("key list")), "{x01:?}");
    assert!(!x01.iter().any(|m| m.contains("`m_plain`")), "{x01:?}");
}

/// `if m.exists(k) { m[j] } else { {} }` is the place `m[j]` only when `k`
/// is `j`: with another key the row is replaced, which EVM cannot lower.
#[test]
fn conditional_map_alias_with_a_different_key_is_not_the_place() {
    let route = |exists_key: &str| {
        format!(
            r#"entity Alias {{
 routes {{#[factory_only] constructor()=>[] put(outer:u64,key:u64,value:u64)=>[]}}
 owned:HashMap<u64,HashMap<u64,u64>> {{
  in constructor()=>{{}}
  in put(outer,key,value)=>{{
   let inner=if owned.exists({exists_key}){{owned[outer]}}else{{{{}}}};
   owned.update(outer,inner.update(key,value))
  }}
 }}
}}"#
        )
    };
    let refused = |src: &str| {
        let p = parse(src);
        validate(&p)
            .into_iter()
            .chain(check_target_compat(&p, Target::Evm, true))
            .filter(|d| d.severity == Severity::Error)
            .map(|d| d.code)
            .collect::<Vec<_>>()
    };
    assert!(refused(&route("outer")).is_empty(), "{:?}", refused(&route("outer")));
    let codes = refused(&route("key"));
    assert!(codes.contains(&"E17"), "{codes:?}");
}

/// T30: a string literal initializes a `let` declared `String`.
#[test]
fn t30_admits_string_literal_for_a_string_let() {
    let src = r#"
entity Book {
    routes { #[factory_only] constructor() => [] view get(k: String) -> u64 => [ return(m[k]) ] }
    m: HashMap<String, u64> { in constructor() => {} }
}
test "typed" for Book { let key: String = "key" call get(key) expect return 0 }
"#;
    assert!(!errors(src).contains(&"T30"), "{:?}", errors(src));
}
