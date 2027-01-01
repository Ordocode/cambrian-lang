// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

use cambrian_transpiler::ast::*;
use cambrian_transpiler::ExprParser;
use cambrian_transpiler::BlockBodyParser;

use cambrian_core::U256;
// ===== Node identity and source spans =====

#[test]
fn parsed_expressions_carry_distinct_ids_and_source_spans() {
    let src = "a + f(b, 7)";
    let e = ExprParser::new().parse(src).unwrap();
    let span = e.span().expect("root span");
    assert_eq!(&src[span.start..span.end], src);
    let ExprKind::BinOp(lhs, BinOp::Add, rhs) = &e.kind else { panic!("{e:?}") };
    let ExprKind::FnCall(_, args) = &rhs.kind else { panic!("{rhs:?}") };
    let text = |x: &Expr| {
        let s = x.span().expect("child span");
        &src[s.start..s.end]
    };
    assert_eq!(text(lhs), "a");
    assert_eq!(text(rhs), "f(b, 7)");
    assert_eq!(text(&args[1]), "7");
    let ids = [e.id, lhs.id, rhs.id, args[0].id, args[1].id];
    let distinct: std::collections::HashSet<_> = ids.iter().collect();
    assert_eq!(distinct.len(), ids.len());
    assert_eq!(e.clone().id, e.id);
}

#[test]
fn derived_expressions_report_their_origin_span() {
    let src = "x * 2";
    let parsed = ExprParser::new().parse(src).unwrap();
    let derived = Expr::derived(ExprKind::Ident("tmp".into()), &parsed);
    assert_eq!(derived.id.origin(), Some(parsed.id));
    assert_eq!(derived.span(), parsed.span());
    assert_eq!(Expr::new(ExprKind::Ident("tmp".into())).span(), None);
}

// ===== 1.3.2: Literals =====

#[test]
fn parse_int_literal() {
    let result = ExprParser::new().parse("42").unwrap();
    assert_eq!(result, Expr::new(ExprKind::IntLiteral(U256::from_u128(42))));
}

#[test]
fn parse_int_literal_zero() {
    let result = ExprParser::new().parse("0").unwrap();
    assert_eq!(result, Expr::new(ExprKind::IntLiteral(U256::ZERO)));
}

#[test]
fn parse_hex_literal() {
    let result = ExprParser::new().parse("0xFF").unwrap();
    assert_eq!(result, Expr::new(ExprKind::IntLiteral(U256::from_hex_digits("FF").unwrap())));
}

#[test]
fn parse_hex_literal_long() {
    let result = ExprParser::new().parse("0xFFFFFFFF").unwrap();
    assert_eq!(result, Expr::new(ExprKind::IntLiteral(U256::from_hex_digits("FFFFFFFF").unwrap())));
}

#[test]
fn parse_string_literal() {
    let result = ExprParser::new().parse(r#""hello""#).unwrap();
    assert_eq!(result, Expr::new(ExprKind::StringLiteral("hello".into())));
}

#[test]
fn parse_bool_true() {
    let result = ExprParser::new().parse("true").unwrap();
    assert_eq!(result, Expr::new(ExprKind::BoolLiteral(true)));
}

#[test]
fn parse_bool_false() {
    let result = ExprParser::new().parse("false").unwrap();
    assert_eq!(result, Expr::new(ExprKind::BoolLiteral(false)));
}

#[test]
fn parse_empty_collection() {
    let result = ExprParser::new().parse("{}").unwrap();
    assert_eq!(result, Expr::new(ExprKind::EmptyCollection));
}

// ===== 1.3.3: Basic expressions =====

#[test]
fn parse_ident() {
    let result = ExprParser::new().parse("x").unwrap();
    assert_eq!(result, Expr::new(ExprKind::Ident("x".into())));
}

#[test]
fn parse_ident_with_prefix() {
    let result = ExprParser::new().parse("m_owner_key").unwrap();
    assert_eq!(result, Expr::new(ExprKind::Ident("m_owner_key".into())));
}

#[test]
fn parse_add() {
    let result = ExprParser::new().parse("a + b").unwrap();
    assert_eq!(result, Expr::new(ExprKind::BinOp(
        Box::new(Expr::new(ExprKind::Ident("a".into()))),
        BinOp::Add,
        Box::new(Expr::new(ExprKind::Ident("b".into()))),
    )));
}

#[test]
fn parse_precedence_mul_over_add() {
    // a + b * c  =>  a + (b * c)
    let result = ExprParser::new().parse("a + b * c").unwrap();
    assert_eq!(result, Expr::new(ExprKind::BinOp(
        Box::new(Expr::new(ExprKind::Ident("a".into()))),
        BinOp::Add,
        Box::new(Expr::new(ExprKind::BinOp(
            Box::new(Expr::new(ExprKind::Ident("b".into()))),
            BinOp::Mul,
            Box::new(Expr::new(ExprKind::Ident("c".into()))),
        ))),
    )));
}

#[test]
fn parse_precedence_comparison_over_logical() {
    // a > 0 && b < 10  =>  (a > 0) && (b < 10)
    let result = ExprParser::new().parse("a > 0 && b < 10").unwrap();
    assert_eq!(result, Expr::new(ExprKind::BinOp(
        Box::new(Expr::new(ExprKind::BinOp(
            Box::new(Expr::new(ExprKind::Ident("a".into()))),
            BinOp::Gt,
            Box::new(Expr::new(ExprKind::IntLiteral(U256::ZERO))),
        ))),
        BinOp::And,
        Box::new(Expr::new(ExprKind::BinOp(
            Box::new(Expr::new(ExprKind::Ident("b".into()))),
            BinOp::Lt,
            Box::new(Expr::new(ExprKind::IntLiteral(U256::from_u128(10)))),
        ))),
    )));
}

#[test]
fn parse_bitwise_shift() {
    let result = ExprParser::new().parse("mask >> 8").unwrap();
    assert_eq!(result, Expr::new(ExprKind::BinOp(
        Box::new(Expr::new(ExprKind::Ident("mask".into()))),
        BinOp::Shr,
        Box::new(Expr::new(ExprKind::IntLiteral(U256::from_u128(8)))),
    )));
}

#[test]
fn parse_bitwise_and() {
    let result = ExprParser::new().parse("x & 0xFF").unwrap();
    assert_eq!(result, Expr::new(ExprKind::BinOp(
        Box::new(Expr::new(ExprKind::Ident("x".into()))),
        BinOp::BitAnd,
        Box::new(Expr::new(ExprKind::IntLiteral(U256::from_hex_digits("FF").unwrap()))),
    )));
}

#[test]
fn parse_bitwise_or() {
    let result = ExprParser::new().parse("mask | flag").unwrap();
    assert_eq!(result, Expr::new(ExprKind::BinOp(
        Box::new(Expr::new(ExprKind::Ident("mask".into()))),
        BinOp::BitOr,
        Box::new(Expr::new(ExprKind::Ident("flag".into()))),
    )));
}

#[test]
fn parse_not_equal() {
    let result = ExprParser::new().parse("a != 0").unwrap();
    assert_eq!(result, Expr::new(ExprKind::BinOp(
        Box::new(Expr::new(ExprKind::Ident("a".into()))),
        BinOp::Ne,
        Box::new(Expr::new(ExprKind::IntLiteral(U256::ZERO))),
    )));
}

#[test]
fn parse_unary_not() {
    let result = ExprParser::new().parse("!flag").unwrap();
    assert_eq!(result, Expr::new(ExprKind::UnaryOp(UnaryOp::Not, Box::new(Expr::new(ExprKind::Ident("flag".into()))))));
}

#[test]
fn parse_unary_deref() {
    let result = ExprParser::new().parse("*owner").unwrap();
    assert_eq!(result, Expr::new(ExprKind::UnaryOp(UnaryOp::Deref, Box::new(Expr::new(ExprKind::Ident("owner".into()))))));
}

#[test]
fn parse_parens() {
    let result = ExprParser::new().parse("(a + b) * c").unwrap();
    assert_eq!(result, Expr::new(ExprKind::BinOp(
        Box::new(Expr::new(ExprKind::BinOp(
            Box::new(Expr::new(ExprKind::Ident("a".into()))),
            BinOp::Add,
            Box::new(Expr::new(ExprKind::Ident("b".into()))),
        ))),
        BinOp::Mul,
        Box::new(Expr::new(ExprKind::Ident("c".into()))),
    )));
}

// ===== 1.3.4: Complex expressions =====

#[test]
fn parse_field_access() {
    let result = ExprParser::new().parse("txn.index").unwrap();
    assert_eq!(result, Expr::new(ExprKind::FieldAccess(
        Box::new(Expr::new(ExprKind::Ident("txn".into()))),
        "index".into(),
    )));
}

#[test]
fn parse_chained_field_access() {
    let result = ExprParser::new().parse("a.b.c").unwrap();
    assert_eq!(result, Expr::new(ExprKind::FieldAccess(
        Box::new(Expr::new(ExprKind::FieldAccess(
            Box::new(Expr::new(ExprKind::Ident("a".into()))),
            "b".into(),
        ))),
        "c".into(),
    )));
}

#[test]
fn parse_index() {
    let result = ExprParser::new().parse("owners[0]").unwrap();
    assert_eq!(result, Expr::new(ExprKind::Index(
        Box::new(Expr::new(ExprKind::Ident("owners".into()))),
        Box::new(Expr::new(ExprKind::IntLiteral(U256::ZERO))),
    )));
}

#[test]
fn parse_index_with_expr() {
    let result = ExprParser::new().parse("m_custodians[msg::pubkey]").unwrap();
    assert_eq!(result, Expr::new(ExprKind::Index(
        Box::new(Expr::new(ExprKind::Ident("m_custodians".into()))),
        Box::new(Expr::new(ExprKind::MsgField("pubkey".into()))),
    )));
}

#[test]
fn parse_method_call_no_args() {
    let result = ExprParser::new().parse("owners.len()").unwrap();
    assert_eq!(result, Expr::new(ExprKind::MethodCall(
        Box::new(Expr::new(ExprKind::Ident("owners".into()))),
        "len".into(),
        vec![],
    )));
}

#[test]
fn parse_method_call_with_arg() {
    let result = ExprParser::new().parse("acc.exists(*owner)").unwrap();
    assert_eq!(result, Expr::new(ExprKind::MethodCall(
        Box::new(Expr::new(ExprKind::Ident("acc".into()))),
        "exists".into(),
        vec![Expr::new(ExprKind::UnaryOp(UnaryOp::Deref, Box::new(Expr::new(ExprKind::Ident("owner".into())))))],
    )));
}

#[test]
fn parse_method_call_two_args() {
    let result = ExprParser::new().parse("acc.insert(*owner, true)").unwrap();
    assert_eq!(result, Expr::new(ExprKind::MethodCall(
        Box::new(Expr::new(ExprKind::Ident("acc".into()))),
        "insert".into(),
        vec![
            Expr::new(ExprKind::UnaryOp(UnaryOp::Deref, Box::new(Expr::new(ExprKind::Ident("owner".into()))))),
            Expr::new(ExprKind::BoolLiteral(true)),
        ],
    )));
}

#[test]
fn parse_fn_call() {
    let result = ExprParser::new().parse("check_bit(mask, index)").unwrap();
    assert_eq!(result, Expr::new(ExprKind::FnCall(
        "check_bit".into(),
        vec![Expr::new(ExprKind::Ident("mask".into())), Expr::new(ExprKind::Ident("index".into()))],
    )));
}

#[test]
fn parse_fn_call_no_args() {
    let result = ExprParser::new().parse("foo()").unwrap();
    assert_eq!(result, Expr::new(ExprKind::FnCall("foo".into(), vec![])));
}

// ===== 1.3.5: Control flow =====

// if/let/blocks are parsed via BlockBodyParser (they only appear inside { })

#[test]
fn parse_if_else() {
    let result = BlockBodyParser::new().parse("if a <= b { a } else { b }").unwrap();
    assert_eq!(result, Expr::new(ExprKind::If(
        Box::new(Expr::new(ExprKind::BinOp(
            Box::new(Expr::new(ExprKind::Ident("a".into()))),
            BinOp::Le,
            Box::new(Expr::new(ExprKind::Ident("b".into()))),
        ))),
        Box::new(Expr::new(ExprKind::Ident("a".into()))),
        Some(Box::new(Expr::new(ExprKind::Ident("b".into())))),
    )));
}

#[test]
fn parse_if_without_else() {
    let result = BlockBodyParser::new().parse("if x > 0 { x }").unwrap();
    assert_eq!(result, Expr::new(ExprKind::If(
        Box::new(Expr::new(ExprKind::BinOp(
            Box::new(Expr::new(ExprKind::Ident("x".into()))),
            BinOp::Gt,
            Box::new(Expr::new(ExprKind::IntLiteral(U256::ZERO))),
        ))),
        Box::new(Expr::new(ExprKind::Ident("x".into()))),
        None,
    )));
}

#[test]
fn parse_block_with_let() {
    let result = BlockBodyParser::new().parse("let x = 5; x").unwrap();
    assert_eq!(result, Expr::new(ExprKind::Let(
        Pattern::Ident("x".into()),
        Box::new(Expr::new(ExprKind::IntLiteral(U256::from_u128(5)))),
        Box::new(Expr::new(ExprKind::Ident("x".into()))),
    )));
}

#[test]
fn parse_let_tuple_destructure() {
    let result = BlockBodyParser::new().parse("let (a, b) = pair; a").unwrap();
    assert_eq!(result, Expr::new(ExprKind::Let(
        Pattern::Tuple(vec![Pattern::Ident("a".into()), Pattern::Ident("b".into())]),
        Box::new(Expr::new(ExprKind::Ident("pair".into()))),
        Box::new(Expr::new(ExprKind::Ident("a".into()))),
    )));
}

// ===== Wrapping arithmetic =====

#[test]
fn parse_wrapping_add() {
    let result = ExprParser::new().parse("a +% b").unwrap();
    assert_eq!(result, Expr::new(ExprKind::BinOp(
        Box::new(Expr::new(ExprKind::Ident("a".into()))),
        BinOp::WrappingAdd,
        Box::new(Expr::new(ExprKind::Ident("b".into()))),
    )));
}

#[test]
fn parse_wrapping_sub() {
    let result = ExprParser::new().parse("a -% b").unwrap();
    assert_eq!(result, Expr::new(ExprKind::BinOp(
        Box::new(Expr::new(ExprKind::Ident("a".into()))),
        BinOp::WrappingSub,
        Box::new(Expr::new(ExprKind::Ident("b".into()))),
    )));
}

#[test]
fn parse_wrapping_mul() {
    let result = ExprParser::new().parse("a *% b").unwrap();
    assert_eq!(result, Expr::new(ExprKind::BinOp(
        Box::new(Expr::new(ExprKind::Ident("a".into()))),
        BinOp::WrappingMul,
        Box::new(Expr::new(ExprKind::Ident("b".into()))),
    )));
}

// ===== Range and for =====

#[test]
fn parse_range_expr() {
    let result = ExprParser::new().parse("0..10").unwrap();
    assert_eq!(result, Expr::new(ExprKind::Range(
        Box::new(Expr::new(ExprKind::IntLiteral(U256::ZERO))),
        Box::new(Expr::new(ExprKind::IntLiteral(U256::from_u128(10)))),
    )));
}

#[test]
fn parse_for_expr() {
    let result = BlockBodyParser::new().parse("for i in 0..n { i * 2 }").unwrap();
    if let Expr { kind: ExprKind::For(pat, iter, body), .. } = result {
        assert_eq!(pat, Pattern::Ident("i".into()));
        assert!(matches!(*iter, Expr { kind: ExprKind::Range(_, _), .. }));
        assert!(matches!(*body, Expr { kind: ExprKind::BinOp(_, BinOp::Mul, _), .. }));
    } else {
        panic!("Expected For expression");
    }
}

#[test]
fn parse_for_over_collection() {
    let result = BlockBodyParser::new().parse("for x in items { x + 1 }").unwrap();
    if let Expr { kind: ExprKind::For(pat, iter, body), .. } = result {
        assert_eq!(pat, Pattern::Ident("x".into()));
        assert_eq!(*iter, Expr::new(ExprKind::Ident("items".into())));
        assert!(matches!(*body, Expr { kind: ExprKind::BinOp(_, BinOp::Add, _), .. }));
    } else {
        panic!("Expected For expression");
    }
}

// ===== Option destructuring =====

#[test]
fn parse_let_some_destructure() {
    let result = BlockBodyParser::new().parse("let some(x) = opt; x").unwrap();
    assert_eq!(result, Expr::new(ExprKind::Let(
        Pattern::Some(Box::new(Pattern::Ident("x".into()))),
        Box::new(Expr::new(ExprKind::Ident("opt".into()))),
        Box::new(Expr::new(ExprKind::Ident("x".into()))),
    )));
}

#[test]
fn parse_let_none_pattern() {
    let result = BlockBodyParser::new().parse("let none = opt; 0").unwrap();
    assert_eq!(result, Expr::new(ExprKind::Let(
        Pattern::None,
        Box::new(Expr::new(ExprKind::Ident("opt".into()))),
        Box::new(Expr::new(ExprKind::IntLiteral(U256::ZERO))),
    )));
}

#[test]
fn parse_match_with_some_none() {
    let result = BlockBodyParser::new().parse(
        "match opt { some(x) => x, none => 0 }"
    ).unwrap();
    if let Expr { kind: ExprKind::Match(_, arms), .. } = result {
        assert_eq!(arms.len(), 2);
        assert_eq!(arms[0].pattern, MatchPattern::Some(Pattern::Ident("x".into())));
        assert_eq!(arms[1].pattern, MatchPattern::None);
    } else {
        panic!("Expected Match");
    }
}

// ===== 1.3.6: Closures =====

#[test]
fn parse_simple_closure() {
    let result = ExprParser::new().parse("|x| x").unwrap();
    assert_eq!(result, Expr::new(ExprKind::Closure(
        vec![Pattern::Ident("x".into())],
        Box::new(Expr::new(ExprKind::Ident("x".into()))),
    )));
}

#[test]
fn parse_closure_two_params() {
    let result = ExprParser::new().parse("|a, b| a + b").unwrap();
    assert_eq!(result, Expr::new(ExprKind::Closure(
        vec![Pattern::Ident("a".into()), Pattern::Ident("b".into())],
        Box::new(Expr::new(ExprKind::BinOp(
            Box::new(Expr::new(ExprKind::Ident("a".into()))),
            BinOp::Add,
            Box::new(Expr::new(ExprKind::Ident("b".into()))),
        ))),
    )));
}

#[test]
fn parse_closure_with_destructure() {
    let result = ExprParser::new().parse("|(_, owner)| *owner != 0").unwrap();
    assert_eq!(result, Expr::new(ExprKind::Closure(
        vec![Pattern::Tuple(vec![Pattern::Wildcard, Pattern::Ident("owner".into())])],
        Box::new(Expr::new(ExprKind::BinOp(
            Box::new(Expr::new(ExprKind::UnaryOp(UnaryOp::Deref, Box::new(Expr::new(ExprKind::Ident("owner".into())))))),
            BinOp::Ne,
            Box::new(Expr::new(ExprKind::IntLiteral(U256::ZERO))),
        ))),
    )));
}

// ===== 1.3.7: Special expressions =====

#[test]
fn parse_temporal_ref() {
    let result = ExprParser::new().parse("^m_custodian_count").unwrap();
    assert_eq!(result, Expr::new(ExprKind::TemporalRef("m_custodian_count".into())));
}

#[test]
fn parse_macro_ref() {
    let result = ExprParser::new().parse("@cleaned_transactions()").unwrap();
    assert_eq!(result, Expr::new(ExprKind::MacroRef("cleaned_transactions".into(), vec![])));
}

#[test]
fn parse_macro_ref_with_arg() {
    let result = ExprParser::new().parse("@custodian_not_confirmed(transaction_id)").unwrap();
    assert_eq!(result, Expr::new(ExprKind::MacroRef(
        "custodian_not_confirmed".into(),
        vec![Expr::new(ExprKind::Ident("transaction_id".into()))],
    )));
}

#[test]
fn parse_msg_field_sender() {
    let result = ExprParser::new().parse("msg::sender").unwrap();
    assert_eq!(result, Expr::new(ExprKind::MsgField("sender".into())));
}

#[test]
fn parse_msg_field_timestamp() {
    let result = ExprParser::new().parse("msg::timestamp").unwrap();
    assert_eq!(result, Expr::new(ExprKind::MsgField("timestamp".into())));
}

#[test]
fn parse_msg_field_pubkey() {
    let result = ExprParser::new().parse("msg::pubkey").unwrap();
    assert_eq!(result, Expr::new(ExprKind::MsgField("pubkey".into())));
}

#[test]
fn parse_msg_field_int() {
    let result = ExprParser::new().parse("msg::int").unwrap();
    assert_eq!(result, Expr::new(ExprKind::MsgField("int".into())));
}

#[test]
fn parse_msg_field_ext() {
    let result = ExprParser::new().parse("msg::ext").unwrap();
    assert_eq!(result, Expr::new(ExprKind::MsgField("ext".into())));
}

#[test]
fn parse_msg_field_body() {
    let result = ExprParser::new().parse("msg::body").unwrap();
    assert_eq!(result, Expr::new(ExprKind::MsgField("body".into())));
}

#[test]
fn parse_sys_field_now() {
    let result = ExprParser::new().parse("sys::now").unwrap();
    assert_eq!(result, Expr::new(ExprKind::SysField("now".into())));
}

#[test]
fn parse_sys_field_address() {
    let result = ExprParser::new().parse("sys::address").unwrap();
    assert_eq!(result, Expr::new(ExprKind::SysField("address".into())));
}

#[test]
fn parse_sys_field_logicaltime() {
    let result = ExprParser::new().parse("sys::logicaltime").unwrap();
    assert_eq!(result, Expr::new(ExprKind::SysField("logicaltime".into())));
}

#[test]
fn parse_sys_field_rnd_seed() {
    let result = ExprParser::new().parse("sys::rnd_seed").unwrap();
    assert_eq!(result, Expr::new(ExprKind::SysField("rnd_seed".into())));
}

#[test]
fn parse_cast() {
    let result = ExprParser::new().parse("i as uint8").unwrap();
    assert_eq!(result, Expr::new(ExprKind::Cast(
        Box::new(Expr::new(ExprKind::Ident("i".into()))),
        Type::Simple("uint8".into()),
    )));
}

#[test]
fn parse_tuple_expr() {
    let result = ExprParser::new().parse("(a, b)").unwrap();
    assert_eq!(result, Expr::new(ExprKind::Tuple(vec![
        Expr::new(ExprKind::Ident("a".into())),
        Expr::new(ExprKind::Ident("b".into())),
    ])));
}

// Record construct/update parsed via BlockBodyParser (only in block/let/closure contexts)

#[test]
fn parse_record_construct() {
    let result = BlockBodyParser::new().parse("CustodianInfo { index: *index, pubkey: *pubkey }").unwrap();
    assert_eq!(result, Expr::new(ExprKind::RecordConstruct(
        "CustodianInfo".into(),
        vec![
            ("index".into(), Expr::new(ExprKind::UnaryOp(UnaryOp::Deref, Box::new(Expr::new(ExprKind::Ident("index".into())))))),
            ("pubkey".into(), Expr::new(ExprKind::UnaryOp(UnaryOp::Deref, Box::new(Expr::new(ExprKind::Ident("pubkey".into())))))),
        ],
    )));
}

#[test]
fn parse_record_update() {
    let result = BlockBodyParser::new().parse("let x = txn { signs_received: txn.signs_received + 1 }; x").unwrap();
    match result {
        Expr { kind: ExprKind::Let(_, val, _), .. } => {
            assert_eq!(*val, Expr::new(ExprKind::RecordUpdate(
                Box::new(Expr::new(ExprKind::Ident("txn".into()))),
                vec![
                    ("signs_received".into(), Expr::new(ExprKind::BinOp(
                        Box::new(Expr::new(ExprKind::FieldAccess(Box::new(Expr::new(ExprKind::Ident("txn".into()))), "signs_received".into()))),
                        BinOp::Add,
                        Box::new(Expr::new(ExprKind::IntLiteral(U256::from_u128(1)))),
                    ))),
                ],
            )));
        }
        other => panic!("Expected Let, got {:?}", other),
    }
}

// ===== Phase 5D Group 1: New literals =====

#[test]
fn parse_underscore_in_number() {
    let result = ExprParser::new().parse("1_000_000").unwrap();
    assert_eq!(result, Expr::new(ExprKind::IntLiteral(U256::from_u128(1000000))));
}

#[test]
fn parse_underscore_in_number_small() {
    let result = ExprParser::new().parse("10_000").unwrap();
    assert_eq!(result, Expr::new(ExprKind::IntLiteral(U256::from_u128(10000))));
}

#[test]
fn parse_binary_literal() {
    let result = ExprParser::new().parse("0b101010").unwrap();
    assert_eq!(result, Expr::new(ExprKind::IntLiteral(U256::from_u128(42))));
}

#[test]
fn parse_binary_literal_with_underscores() {
    let result = ExprParser::new().parse("0b1111_0000").unwrap();
    assert_eq!(result, Expr::new(ExprKind::IntLiteral(U256::from_u128(240))));
}

#[test]
fn parse_array_literal_empty() {
    let result = ExprParser::new().parse("array()").unwrap();
    assert_eq!(result, Expr::new(ExprKind::ArrayLit(vec![])));
}

#[test]
fn parse_array_literal_ints() {
    let result = ExprParser::new().parse("array(1, 2, 3)").unwrap();
    assert_eq!(result, Expr::new(ExprKind::ArrayLit(vec![
        Expr::new(ExprKind::IntLiteral(U256::from_u128(1))),
        Expr::new(ExprKind::IntLiteral(U256::from_u128(2))),
        Expr::new(ExprKind::IntLiteral(U256::from_u128(3))),
    ])));
}

#[test]
fn parse_array_literal_strings() {
    let result = ExprParser::new().parse(r#"array("a", "b")"#).unwrap();
    assert_eq!(result, Expr::new(ExprKind::ArrayLit(vec![
        Expr::new(ExprKind::StringLiteral("a".to_string())),
        Expr::new(ExprKind::StringLiteral("b".to_string())),
    ])));
}

#[test]
fn parse_bytes_literal() {
    let result = ExprParser::new().parse(r#"b"hello""#).unwrap();
    assert_eq!(result, Expr::new(ExprKind::BytesLiteral(b"hello".to_vec())));
}

#[test]
fn parse_bytes_literal_empty() {
    let result = ExprParser::new().parse(r#"b"""#).unwrap();
    assert_eq!(result, Expr::new(ExprKind::BytesLiteral(vec![])));
}

// ===== Complex expressions from multisig.cam =====

#[test]
fn parse_complex_bitwise() {
    // (mask >> (8 * index)) & 0xFF
    let result = ExprParser::new().parse("(mask >> (8 * index)) & 0xFF").unwrap();
    match result {
        Expr { kind: ExprKind::BinOp(_, BinOp::BitAnd, _), .. } => {},
        other => panic!("Expected BitAnd at top level, got {:?}", other),
    }
}

#[test]
fn parse_method_chain_iter_filter() {
    let result = ExprParser::new().parse("owners.iter().filter(|x| *x != 0)").unwrap();
    match &result {
        Expr { kind: ExprKind::MethodCall(recv, method, args), .. } => {
            assert_eq!(method, "filter");
            assert_eq!(args.len(), 1);
            match recv.as_ref() {
                Expr { kind: ExprKind::MethodCall(_, m, _), .. } => assert_eq!(m, "iter"),
                other => panic!("Expected MethodCall(iter), got {:?}", other),
            }
        }
        other => panic!("Expected MethodCall, got {:?}", other),
    }
}

// ===== Gap 3: Unary Neg operator =====

#[test]
fn parse_unary_neg_ident() {
    let result = ExprParser::new().parse("-x").unwrap();
    match &result {
        Expr { kind: ExprKind::UnaryOp(UnaryOp::Neg, inner), .. } => {
            assert_eq!(**inner, Expr::new(ExprKind::Ident("x".into())));
        }
        other => panic!("Expected UnaryOp(Neg, _), got {:?}", other),
    }
}

#[test]
fn parse_unary_neg_literal() {
    let result = ExprParser::new().parse("-42").unwrap();
    match &result {
        Expr { kind: ExprKind::UnaryOp(UnaryOp::Neg, inner), .. } => {
            assert_eq!(**inner, Expr::new(ExprKind::IntLiteral(U256::from_u128(42))));
        }
        other => panic!("Expected UnaryOp(Neg, _), got {:?}", other),
    }
}

#[test]
fn parse_unary_neg_paren() {
    let result = ExprParser::new().parse("-(x + 1)").unwrap();
    match &result {
        Expr { kind: ExprKind::UnaryOp(UnaryOp::Neg, _), .. } => {}
        other => panic!("Expected UnaryOp(Neg, _), got {:?}", other),
    }
}

#[test]
fn parse_double_neg() {
    let result = ExprParser::new().parse("--x").unwrap();
    match &result {
        Expr { kind: ExprKind::UnaryOp(UnaryOp::Neg, inner), .. } => {
            match inner.as_ref() {
                Expr { kind: ExprKind::UnaryOp(UnaryOp::Neg, _), .. } => {}
                other => panic!("Expected inner Neg, got {:?}", other),
            }
        }
        other => panic!("Expected UnaryOp(Neg, _), got {:?}", other),
    }
}

#[test]
fn parse_neg_in_binop() {
    let result = ExprParser::new().parse("a + -b").unwrap();
    match &result {
        Expr { kind: ExprKind::BinOp(_, BinOp::Add, rhs), .. } => {
            match rhs.as_ref() {
                Expr { kind: ExprKind::UnaryOp(UnaryOp::Neg, _), .. } => {}
                other => panic!("Expected UnaryOp(Neg, _), got {:?}", other),
            }
        }
        other => panic!("Expected BinOp, got {:?}", other),
    }
}

// ===== Parse identity over the tracked corpus =====

const PARSE_IDENTITY_MANIFEST: &str = "tests/fixtures/parse_identity/manifest.tsv";

fn fnv1a64(bytes: &[u8]) -> u64 {
    bytes.iter().fold(0xcbf29ce484222325, |h, b| (h ^ u64::from(*b)).wrapping_mul(0x100000001b3))
}

fn program_digest(path: &std::path::Path) -> String {
    let source = std::fs::read_to_string(path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    match cambrian_transpiler::ProgramParser::new().parse(&source) {
        Ok(program) => format!("{:016x}", fnv1a64(format!("{program:?}").as_bytes())),
        Err(_) => "unparsed".to_string(),
    }
}

/// Every tracked `.cam` file keeps the AST it had when the manifest was blessed: grammar
/// changes may make unparsed files parse, but never change an existing parse. Re-bless
/// (`CAMBRIAN_BLESS_PARSE_IDENTITY=1`) only when the AST representation itself changes.
#[test]
fn tracked_corpus_parses_to_the_blessed_ast() {
    let crate_dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    let repo = crate_dir.parent().unwrap();
    let manifest = crate_dir.join(PARSE_IDENTITY_MANIFEST);
    if std::env::var_os("CAMBRIAN_BLESS_PARSE_IDENTITY").is_some() {
        let out = std::process::Command::new("git")
            .args(["ls-files", "*.cam"])
            .current_dir(repo)
            .output()
            .expect("git ls-files");
        let mut text = String::new();
        for rel in String::from_utf8(out.stdout).unwrap().lines() {
            text.push_str(&format!("{rel}\t{}\n", program_digest(&repo.join(rel))));
        }
        std::fs::create_dir_all(manifest.parent().unwrap()).unwrap();
        std::fs::write(&manifest, text).unwrap();
        return;
    }
    let text = std::fs::read_to_string(&manifest).expect("parse identity manifest");
    let mut changed = Vec::new();
    for line in text.lines() {
        let (rel, blessed) = line.split_once('\t').expect("manifest line");
        let path = repo.join(rel);
        if !path.exists() || blessed == "unparsed" {
            continue;
        }
        let now = program_digest(&path);
        if now != blessed {
            changed.push(format!("{rel}: {blessed} -> {now}"));
        }
    }
    assert!(changed.is_empty(), "parse changed for:\n{}", changed.join("\n"));
}

// ===== Record literals in value positions =====

fn record_body(value: &str) -> Expr {
    cambrian_transpiler::ProgramParser::new()
        .parse(&format!("pure fn probe() -> Meta {{ {value} }}"))
        .unwrap_or_else(|error| panic!("{value}: {error:?}"))
        .pure_fns
        .remove(0)
        .body
}

fn parses(source: &str) -> bool {
    cambrian_transpiler::ProgramParser::new().parse(source).is_ok()
}

#[test]
fn nested_record_values_keep_construct_and_update_nodes() {
    let record = record_body("Meta { value: 7 }");
    assert!(matches!(&record.kind, ExprKind::RecordConstruct(name, fields) if name == "Meta" && fields.len() == 1));
    let update = record_body("meta { value: 9 }");
    assert!(matches!(&update.kind, ExprKind::RecordUpdate(base, fields)
        if base.kind == ExprKind::Ident("meta".into()) && fields.len() == 1));
    assert_eq!(
        record_body("consume(Meta { value: 7 }, meta { value: 9 })"),
        Expr::new(ExprKind::FnCall("consume".into(), vec![record, update]))
    );
}

#[test]
fn options_arrays_tuples_and_fields_admit_records() {
    let record = record_body("Meta { value: 7 }");
    assert_eq!(record_body("some(Meta { value: 7 })"), Expr::new(ExprKind::Some(Box::new(record.clone()))));
    assert_eq!(record_body("array(Meta { value: 7 })"), Expr::new(ExprKind::ArrayLit(vec![record.clone()])));
    assert_eq!(
        record_body("(Meta { value: 7 }, 9)"),
        Expr::new(ExprKind::Tuple(vec![record.clone(), record_body("9")]))
    );
    assert_eq!(
        record_body("Outer { inner: Meta { value: 7 } }"),
        Expr::new(ExprKind::RecordConstruct("Outer".into(), vec![("inner".into(), record)]))
    );
}

#[test]
fn record_postfix_and_operators_keep_their_precedence() {
    let record = record_body("Meta { value: 7 }");
    let product = Expr::new(ExprKind::BinOp(Box::new(record_body("2")), BinOp::Mul, Box::new(record_body("3"))));
    assert_eq!(
        record_body("(Meta { value: 7 }).value + 2 * 3"),
        Expr::new(ExprKind::BinOp(
            Box::new(Expr::new(ExprKind::FieldAccess(Box::new(record), "value".into()))),
            BinOp::Add,
            Box::new(product),
        ))
    );
    assert_eq!(
        record_body("Meta { value: 7 }.value + 2 * 3"),
        record_body("(Meta { value: 7 }).value + 2 * 3")
    );
}

#[test]
fn route_let_and_return_take_records_without_blocks() {
    let program = cambrian_transpiler::ProgramParser::new()
        .parse("entity Probe { routes { get() -> Meta => [let meta = Meta { value: 7 }; return(meta { value: 9 })] } }")
        .unwrap();
    let actions = program.entities[0].routes[0].body.actions();
    assert_eq!(actions.len(), 2);
    assert!(matches!(&actions[0], RouteAction::Let { value, .. }
        if matches!(&value.kind, ExprKind::RecordConstruct(name, _) if name == "Meta")));
    assert!(matches!(&actions[1], RouteAction::Return { values } if values == &vec![record_body("meta { value: 9 }")]));
}

#[test]
fn braced_control_heads_read_identifiers_not_records() {
    let ident = |name: &str| Expr::new(ExprKind::Ident(name.into()));
    assert!(matches!(record_body("if ready { 1 } else { 0 }").kind, ExprKind::If(c, _, _) if *c == ident("ready")));
    assert!(matches!(record_body("match subject { _ => { 7 } }").kind, ExprKind::Match(s, _) if *s == ident("subject")));
    assert!(matches!(record_body("for item in items { item }").kind, ExprKind::For(_, i, _) if *i == ident("items")));
}

#[test]
fn delimiters_admit_records_inside_control_heads() {
    let call = Expr::new(ExprKind::FnCall("ready".into(), vec![record_body("Meta { value: 7 }")]));
    assert!(matches!(record_body("if ready(Meta { value: 7 }) { 1 } else { 0 }").kind, ExprKind::If(c, _, _) if *c == call));
    assert!(matches!(record_body("match (Meta { value: 7 }) { _ => { 9 } }").kind,
        ExprKind::Match(s, _) if *s == record_body("Meta { value: 7 }")));
}

#[test]
fn empty_braces_stay_collections_and_member_defaults_keep_their_block() {
    assert_eq!(record_body("{}"), Expr::new(ExprKind::EmptyCollection));
    assert_eq!(record_body("({})"), Expr::new(ExprKind::EmptyCollection));
    for literal in ["Empty {}", "empty {}"] {
        assert!(!parses(&format!("pure fn probe() -> Meta {{ {literal} }}")), "{literal}");
    }
    assert!(parses(
        "entity Probe { routes { run() => [] } m_meta: Meta = (Meta { value: 7 }) { in run() => Meta { value: 9 } } }"
    ));
}

#[test]
fn block_let_and_closure_forms_equal_the_direct_forms() {
    assert_eq!(
        record_body("let meta = Meta { value: 7 }; meta { value: 9 }"),
        record_body("let meta = { Meta { value: 7 } }; meta { value: 9 }")
    );
    assert_eq!(record_body("|x| Meta { value: x }"), record_body("|x| { Meta { value: x } }"));
    assert_eq!(record_body("(Meta { value: 7 })"), record_body("Meta { value: 7 }"));
}

#[test]
fn malformed_records_and_anonymous_objects_stay_parse_errors() {
    for value in ["consume(Meta { value 7 })", "some(Meta { : 7 })", "Meta { value: }", "({value: 7})"] {
        assert!(!parses(&format!("pure fn probe() -> Meta {{ {value} }}")), "{value}");
    }
}

#[test]
fn record_field_validation_still_runs_after_parsing() {
    for literal in ["Meta { other: 7 }", "Meta { value: 7, value: 8 }"] {
        let source = format!("record Meta {{ value: u64 }} pure fn probe() -> Meta {{ consume({literal}) }}");
        let program = cambrian_transpiler::ProgramParser::new().parse(&source).unwrap();
        let diagnostics = cambrian_transpiler::validate::validate(&program);
        assert!(diagnostics.iter().any(|d| d.code == "V68"), "{literal}: {diagnostics:?}");
    }
}

#[test]
fn const_test_let_and_member_transforms_take_records() {
    assert!(parses("record Meta { value: u64 } entity P { const ZERO: Meta = Meta { value: 0 } routes { run() => [] } }"));
    assert!(parses(
        "entity Probe { routes { run(v: u64) => [] } m_meta: Meta { in run(v) => m_meta { value: v } } }"
    ));
    assert!(parses(
        "entity Probe { routes { run(v: u64) => [ p1: [] ] } m_meta: Meta { in run(v) => p1: Meta { value: v } } }"
    ));
    assert!(parses("entity Probe { routes { run() => [] } } test \"t\" for Probe { let m = Meta { value: 1 } call run() }"));
}

#[test]
fn direct_record_values_generate_the_same_models_as_block_forms() {
    use cambrian_transpiler::codegen::{EvmSolidityBackend, LeanBackend, OutputBackend};
    use cambrian_transpiler::project::Project;
    let direct = "record Meta { value: u64 } pure fn take(meta: Meta) -> u64 { meta.value } \
        entity Probe { routes { view get() -> u64 => [let meta = Meta { value: 7 }; return(take(meta { value: 9 }))] } }";
    let blocked = "record Meta { value: u64 } pure fn take(meta: Meta) -> u64 { meta.value } \
        entity Probe { routes { view get() -> u64 => [let meta = { Meta { value: 7 } }; return(take((meta { value: 9 })))] } }";
    let root = tempfile::tempdir().unwrap();
    for (target, profile) in [("evm", "default"), ("lean", "default"), ("lean", "predictable")] {
        let config = format!(
            "name: record_expression\ntarget: {target}\nsources: [source.cam]\nlean:\n  emission_profile: {profile}\n"
        );
        std::fs::write(root.path().join("project.yaml"), config).unwrap();
        let generate = |source: &str| {
            std::fs::write(root.path().join("source.cam"), source).unwrap();
            let project = Project::load(&root.path().join("project.yaml")).unwrap();
            let files = if target == "evm" {
                EvmSolidityBackend { deterministic_addresses: true }.gen_project(&project)
            } else {
                LeanBackend::default().gen_project(&project)
            };
            files
                .into_iter()
                .filter(|(path, _)| path.ends_with(".sol") || path.ends_with(".lean"))
                .collect::<std::collections::BTreeMap<_, _>>()
        };
        let (actual, expected) = (generate(direct), generate(blocked));
        assert!(!actual.is_empty());
        assert_eq!(actual, expected, "{target}/{profile}: record syntax must not change lowering");
    }
}

proptest::proptest! {
    #![proptest_config(proptest::test_runner::Config::with_cases(128))]
    #[test]
    fn delimited_compositions_keep_the_record_ast(
        value in 0u32..=u32::MAX,
        wrappers in proptest::collection::vec(0u8..3, 0..5),
    ) {
        let mut source = format!("Meta {{ value: {value} }}");
        let mut expected = record_body(&source);
        for wrapper in wrappers {
            (source, expected) = match wrapper {
                0 => (format!("consume({source})"), Expr::new(ExprKind::FnCall("consume".into(), vec![expected]))),
                1 => (format!("some({source})"), Expr::new(ExprKind::Some(Box::new(expected)))),
                _ => (format!("array({source})"), Expr::new(ExprKind::ArrayLit(vec![expected]))),
            };
        }
        proptest::prop_assert_eq!(record_body(&source), expected);
    }
}

/// C37 / C49: `Address<` is one token, so `x as Address<I>` is a cast to a
/// typed address while `x as u64 < y` stays a comparison, and `Address<..>`
/// keeps parsing in every type position (nested generics included).
#[test]
fn address_cast_and_address_types_parse() {
    let cast = ExprParser::new().parse("x as Address<Asset>").expect("cast parses");
    assert!(
        matches!(&cast.kind, ExprKind::Cast(_, Type::TypedAddress(n)) if n == "Asset"),
        "{cast:?}"
    );
    let cmp = ExprParser::new().parse("x as u64 < y").expect("comparison parses");
    assert!(matches!(cmp.kind, ExprKind::BinOp(_, BinOp::Lt, _)), "{cmp:?}");
    let src = r#"
extern entity Asset { view route balanceOf(owner: address) -> U256; }
entity E {
    routes {
        f(a: Address<Asset>, xs: Vec<Address<Asset>>) -> Address<Asset> => [ return(a) ]
    }
    m_a: HashMap<address, Address<Asset>> {}
    m_b: HashMap<Address<Asset>, HashMap<address, Address<Asset>>> {}
}
"#;
    let mut program = cambrian_transpiler::ProgramParser::new().parse(src).expect("types parse");
    normalize_program_types(&mut program);
    let e = &program.entities[0];
    assert_eq!(e.routes[0].params[1].ty, Type::Generic("Vec".into(), vec![Type::TypedAddress("Asset".into())]));
    assert_eq!(
        e.members[0].ty,
        Type::Generic("HashMap".into(), vec![Type::Simple("address".into()), Type::TypedAddress("Asset".into())])
    );
    assert_eq!(
        e.members[1].ty,
        Type::Generic(
            "HashMap".into(),
            vec![
                Type::TypedAddress("Asset".into()),
                Type::Generic("HashMap".into(), vec![Type::Simple("address".into()), Type::TypedAddress("Asset".into())]),
            ]
        )
    );
}
