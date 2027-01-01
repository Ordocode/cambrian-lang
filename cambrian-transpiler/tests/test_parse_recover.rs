// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

use cambrian_transpiler::parse_recover::recover_parse_diagnostics;

#[test]
fn recover_five_independent_top_level_errors() {
    let src = r#"
entity A
entity B
entity C
entity D
entity E
"#;
    let diags = recover_parse_diagnostics(src, "five.cam", 32);
    assert!(
        diags.len() >= 4,
        "expected at least 4 parse diagnostics, got {}: {:?}",
        diags.len(),
        diags.iter().map(|d| (&d.code, &d.message, &d.span)).collect::<Vec<_>>()
    );
    assert!(diags.iter().all(|d| d.code.starts_with("PARSE_")));
    assert!(diags.iter().all(|d| d.path.as_deref() == Some("five.cam")));
    assert!(diags.iter().any(|d| d.span.as_ref().map(|s| s.line >= 1).unwrap_or(false)));
}

#[test]
fn parse_stamps_file_id_on_span() {
    let src = "entity E { routes { go() => [] } m_x: u64 { in go() => 0 } }";
    cambrian_transpiler::ast::reset_file_table();
    let _g = cambrian_transpiler::ast::begin_parse_file("stamp.cam", src);
    let p = cambrian_transpiler::ProgramParser::new()
        .parse(src)
        .expect("valid program");
    assert_ne!(p.entities[0].span.file_id, 0);
    let (path, _) = cambrian_transpiler::ast::file_source(p.entities[0].span.file_id)
        .expect("file table entry");
    assert_eq!(path, "stamp.cam");
}

#[test]
fn recover_valid_program_is_empty() {
    let src = r#"
entity E {
    routes { go() => [] }
    m_x: u64 { in go() => 0 }
}
"#;
    let diags = recover_parse_diagnostics(src, "ok.cam", 32);
    assert!(diags.is_empty(), "valid program must not emit recovery diags: {:?}", diags);
}

#[test]
fn recover_respects_max_errors() {
    let src = r#"
entity A
entity B
entity C
entity D
entity E
"#;
    let diags = recover_parse_diagnostics(src, "five.cam", 2);
    assert_eq!(diags.len(), 2);
}

const POCKET: &str = r#"
entity Pocket {
    routes { credit(key: u64, delta: u64) => [] }
    m_scores: HashMap<u64, u64> { in credit(key, delta) => m_scores }
    m_total: u64 { in credit(_, delta) => m_total + delta }
}
"#;

#[test]
fn test_map_key_error_is_located_and_does_not_cascade() {
    let bad = "test \"bad\" for Pocket with { m_scores: { 0x91 + 0 => 3 }, m_total: 0 } {\n    call credit(9, 1)\n    expect state { m_total: 1 }\n}\n";
    let ok = "test \"ok\" for Pocket with { m_scores: { 9 => 99 } } {\n    call credit(9, 1)\n}\n";
    let src = format!("{POCKET}{bad}{ok}");
    let diags = recover_parse_diagnostics(&src, "mapkey.cam", 32);
    assert_eq!(diags.len(), 1, "{:?}", diags.iter().map(|d| (&d.code, &d.message)).collect::<Vec<_>>());
    let d = &diags[0];
    assert_eq!(d.code, "PARSE_USER");
    assert_eq!(d.message, cambrian_transpiler::ast::TEST_MAP_KEY_UNSUPPORTED);
    let span = d.span.as_ref().expect("map-key error carries the key's span");
    assert_eq!(&src[span.byte_start..span.byte_end], "0x91 + 0");
}

#[test]
fn recovery_after_a_map_key_error_still_reports_later_declarations() {
    let bad = "test \"bad\" for Pocket with { m_scores: { alice.x => 3 } } {\n    call credit(9, 1)\n}\n";
    let broken = "test \"broken\" for Pocket {\n    call credit(9 1)\n}\n";
    let src = format!("{POCKET}{bad}{broken}");
    let diags = recover_parse_diagnostics(&src, "mapkey.cam", 32);
    let codes: Vec<_> = diags.iter().map(|d| d.code).collect();
    assert_eq!(codes, ["PARSE_USER", "PARSE_UNEXPECTED_TOKEN"], "{diags:?}");
    let span = diags[1].span.as_ref().unwrap();
    assert_eq!(&src[span.byte_start..span.byte_end], "1");
}
