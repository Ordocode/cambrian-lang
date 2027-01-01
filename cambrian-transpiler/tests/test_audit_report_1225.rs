// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! Regressions where Solidity, the Foundry tests and the Lean statements
//! disagreed, or where the output did not compile.
//! Each source carries its own `test` blocks. EVM verdicts come from
//! `forge test` and skip without `forge`; Lean statements are built, and
//! proved or refuted by evaluation, under `CAMBRIAN_TEST_LEAN_BUILD=1`.

#[path = "harness/tools.rs"]
mod tools;
use cambrian_transpiler::target::Target;
use cambrian_transpiler::validate::{check_target_compat, validate, Severity};
use cambrian_transpiler::ProgramParser;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use tools::has_forge;

static COUNTER: AtomicU64 = AtomicU64::new(0);

/// A generated project in its own temporary directory, removed on drop.
struct Project {
    dir: PathBuf,
    out: PathBuf,
}

impl Drop for Project {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}

/// `settings` is the rest of `project.yaml`: the target and its options.
fn generate(stem: &str, src: &str, settings: &str) -> Project {
    let n = COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("cambrian-audit-1225-{stem}-{}-{n}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("Input.cam"), src).unwrap();
    let yaml = dir.join("project.yaml");
    std::fs::write(&yaml, format!("name: {stem}\nsources: [Input.cam]\noutput_dir: out\n{settings}\n")).unwrap();
    let project = Project { out: dir.join("out"), dir };
    let run = Command::new(env!("CARGO_BIN_EXE_cambrian-transpiler"))
        .arg("--project")
        .arg(&yaml)
        .current_dir(&project.dir)
        .output()
        .expect("run transpiler");
    assert!(run.status.success(), "{stem}: transpile failed:\n{}", String::from_utf8_lossy(&run.stderr));
    project
}

/// Runs the source's tests: the Forge log, or `None` without `forge`.
fn forge(stem: &str, src: &str) -> Option<String> {
    forge_with(stem, src, "target: evm")
}

fn forge_with(stem: &str, src: &str, settings: &str) -> Option<String> {
    let project = generate(stem, src, settings);
    if !has_forge() {
        return None;
    }
    cambrian_transpiler::codegen::evm_test_codegen::install_forge_std(&project.out).unwrap_or_else(|e| panic!("{e}"));
    let run = Command::new("forge").args(["test", "-vv", "--root"]).arg(&project.out).output().expect("forge test");
    let log = format!("{}\n{}", String::from_utf8_lossy(&run.stdout), String::from_utf8_lossy(&run.stderr));
    assert!(!log.contains("Compiler run failed"), "{stem}: solc refused the output:\n{log}");
    Some(log)
}

/// Exactly `passed` tests pass and `failed` tests fail.
#[track_caller]
fn assert_verdicts(log: &str, passed: usize, failed: usize) {
    // A failing test is printed twice: in its suite and in the summary.
    let suites = log.split("Failing tests:").next().unwrap();
    let count = |tag: &str| suites.lines().filter(|l| l.starts_with(tag)).count();
    assert_eq!((count("[PASS]"), count("[FAIL")), (passed, failed), "{log}");
}

// ---------------------------------------------------------------------------
// Same-named types: a program type and an entity's own type of that name
// ---------------------------------------------------------------------------

const SHADOWED: &str = r#"
enum Status { Open, Locked }
enum Item { Empty, Data(u8) }
record Cell { a: u8 }

entity Escrow {
    enum Status { Locked, Open }
    enum Item { Empty, Data(u8, u8), DATA(u8) }
    record Cell { a: u8, b: u8 }
    routes {
        #[factory_only] constructor() => []
        save(x: u8) => []
        view locked() -> bool => [ return(m_status == Status::Locked) ]
        view code() -> u8 => [ let z = match m_status { Status::Locked => 1, _ => 9 }; return(z) ]
        view item() -> u8 => [ let z = match m_item { Item::DATA(v) => v, _ => 99 }; return(z) ]
        view cells(x: u8, y: u8) -> bool => [ return(Cell { a: 1, b: x } == Cell { a: 1, b: y }) ]
        view items(x: u8, y: u8) -> bool => [ return(Item::Data(1, x) == Item::Data(1, y)) ]
    }
    m_status: Status { in save(x) => Status::Open }
    m_item: Item { in save(x) => Item::DATA(x) }
}

entity Plain {
    routes {
        #[factory_only] constructor() => []
        view open() -> bool => [ return(m_status == Status::Open) ]
        view cells(x: u8, y: u8) -> bool => [ return(Cell { a: x } == Cell { a: y }) ]
    }
    m_status: Status {}
}

test "the entity's first variant is the default" for Escrow {
    call constructor()
    call locked()
    expect return true
    call code()
    expect return 1
}
test "a variant only the entity declares" for Escrow {
    call constructor()
    call save(37)
    call item()
    expect return 37
}
test "equality reads every field the entity declares" for Escrow {
    call constructor()
    call cells(1, 2)
    expect return false
    call items(1, 2)
    expect return false
    call items(2, 2)
    expect return true
}
test "an entity without its own type uses the program's" for Plain {
    call constructor()
    call open()
    expect return true
    call cells(3, 3)
    expect return true
}
"#;

#[test]
fn an_entity_type_shadows_the_program_type_of_its_name() {
    if let Some(log) = forge("shadowed-types", SHADOWED) {
        assert_verdicts(&log, 4, 0);
    }
}

// ---------------------------------------------------------------------------
// Operators over two literals
/// `Probe` hides every type the program records `Cell` and `Boxed` are made
/// of; their fields keep the program's meaning.
const HIDDEN_TYPES: &str = r#"
enum Flag { Hot, Cold }
enum Load { Nil, Of(U256, U256) }
record Inner { a: U256, b: U256 }
record Cell { flag: Flag, n: u8 }
record Boxed { item: Inner, load: Load, opt: Option<Flag>, rows: Vec<Inner>, n: u8 }
pure fn fresh() -> Boxed {
    Boxed { item: Inner { a: 10, b: 20 }, load: Load::Of(5, 6), opt: some(Flag::Cold), rows: array(Inner { a: 1, b: 2 }), n: 3 }
}
pure fn cell(x: u8) -> Cell { Cell { flag: Flag::Cold, n: x } }
pure fn hot(f: Flag) -> bool { f == Flag::Hot }
"#;

const HIDDEN_USES: &str = r#"
entity Probe {
    enum Flag { Cold, Hot }
    enum Load { Zip(u8), Nil }
    record Inner { a: u8 }
    routes {
        #[factory_only] constructor() => []
        put(x: u8) => []
        view defaults() -> bool => [ return(hot(m_cell.flag) && m_zero.n == 0 && m_own == Flag::Cold) ]
        view enum_local() -> bool => [ let f = m_cell.flag; return(hot(f)) ]
        view record_local() -> U256 => [ let i = m_box.item; let r = m_box.rows; return(i.b + r[0].a) ]
        view matched() -> bool => [ let z = match m_box.opt { some(f) => hot(f), none => true }; return(z) ]
        view equal() -> bool => [
            return(m_box.item == fresh().item && m_box.load == fresh().load && m_box.rows == fresh().rows)
        ]
        view own_equal(x: u8) -> bool => [ return(m_inner == Inner { a: x }) ]
        view whole() -> Cell => [ return(m_cell) ]
        view boxed() -> Boxed => [ return(m_box) ]
    }
    m_own: Flag {}
    m_inner: Inner {}
    m_zero: Boxed {}
    m_cell: Cell { in put(x) => Cell { flag: cell(x).flag, n: x } }
    m_box: Boxed = fresh() {}
}
test "defaults" for Probe {
    call constructor()
    call defaults() expect return true
    call enum_local() expect return true
}
test "values" for Probe {
    call constructor()
    call put(4)
    expect state { m_cell.n: 4, m_own: Flag::Cold }
    call enum_local() expect return false
    call record_local() expect return 21
    call matched() expect return false
    call equal() expect return true
    call own_equal(0) expect return true
    call own_equal(1) expect return false
    call whole() expect return cell(4)
    call boxed() expect return.item.b == 20
}
test "wrong field" for Probe {
    call constructor()
    call boxed() expect return.item.b == 21
}
test "wrong state" for Probe {
    call constructor()
    call put(4)
    expect state { m_cell.n: 5 }
}
property "a record parameter" (c: Cell) for Probe {
    call constructor()
    call put(c.n)
    call whole() expect return.n == c.n
}
"#;

/// The contract named a hidden program type by its bare name, which is the
/// entity's type there; it goes through an import of its own file now.
#[test]
fn a_hidden_program_type_keeps_its_fields() {
    let src = format!("{HIDDEN_TYPES}{HIDDEN_USES}");
    if let Some(log) = forge("hidden-types", &src) {
        assert_verdicts(&log, 3, 2);
    }
    let project = generate("hidden-types-import", &src, "target: evm");
    let text = read_all(&project.out.join("src"), "sol");
    assert!(text.contains("project.sol\" as _cam_file;"), "{text}");
    let project = generate("no-hidden-types", SHADOWED, "target: evm");
    assert!(!read_all(&project.out, "sol").contains("_cam_file"));
}

/// A pin behind a program record landed inside it when an entity type hid one
/// of the record's fields.
#[test]
fn a_pin_lands_behind_a_record_of_hidden_types() {
    let src = format!(
        r#"{HIDDEN_TYPES}
entity Probe {{
    enum Load {{ Nil }}
    record Inner {{ a: u8 }}
    routes {{
        #[factory_only] constructor() => []
        view tail() -> U256 => [ return(m_tail) ]
        view inner() -> U256 => [ return(m_box.item.b) ]
        view last() -> u8 => [ return(m_box.n) ]
        view rows() -> usize => [ return(m_box.rows.len()) ]
    }}
    m_box: Boxed = fresh() {{}}
    m_inner: Inner {{}}
    m_tail: U256 {{}}
}}
test "the pinned member" for Probe with {{ m_tail: 42 }} {{
    call tail() expect return 42
}}
test "the record before it" for Probe with {{ m_tail: 42 }} {{
    call inner() expect return 20
    call rows() expect return 1
    call last() expect return 3
}}
test "not the zero value" for Probe with {{ m_tail: 42 }} {{
    call tail() expect return 0
}}
"#
    );
    if let Some(log) = forge("hidden-layout", &src) {
        assert_verdicts(&log, 2, 1);
    }
}

/// The upgrade fingerprint describes the program type that is stored, not the
/// entity's type of its name.
#[test]
fn the_storage_fingerprint_reads_hidden_types() {
    let schema = |inner: &str| {
        let src = format!(
            r#"
record Inner {{ {inner} }}
record Boxed {{ item: Inner }}
entity Probe {{
    record Inner {{ z: u8 }}
    routes {{
        #[factory_only] constructor(admin: address) => []
        put(x: u8) => []
        upgrade(t: address, h: bytes32) where msg::sender == m_admin : throw 1 => [ evm::upgradeTo(t, h) ]
    }}
    m_admin: address {{ in constructor(admin) => admin }}
    m_box: Boxed {{}}
    m_own: Inner {{ in put(x) => Inner {{ z: x }} }}
    m_tail: u8 {{ in put(x) => x }}
}}
"#
        );
        let project = generate("hidden-schema", &src, "target: evm\nevm:\n  uups_entities: [Probe]\n  allow_constructor_payable: false");
        let text = read_all(&project.out.join("src"), "sol");
        let at = text.find("cambrian-storage-layout-v1").expect("a fingerprint");
        text[at..].split('"').next().unwrap().to_owned()
    };
    let (one, two) = (schema("a: U256"), schema("a: U256, b: U256"));
    assert!(one.contains(";record Inner{z:u8}") && one.contains(";record program.Inner{a:U256}"), "{one}");
    assert!(two.contains(";record program.Inner{a:U256,b:U256}"), "{two}");
    let tail = |s: &str| s.split(';').find(|p| p.contains(":m_tail:")).unwrap().split(':').next().unwrap().parse::<u64>().unwrap();
    assert_eq!(tail(&two), tail(&one) + 1, "{one}\n{two}");
}

/// The size of a member wider than 255 bytes is its size, not 255.
#[test]
fn the_storage_fingerprint_counts_wide_members() {
    for words in [7, 8, 9] {
        let fields: Vec<String> = (0..words).map(|i| format!("n{i}: U256")).collect();
        let src = format!(
            r#"
record Big {{ {} }}
entity Probe {{
    routes {{
        #[factory_only] constructor(admin: address) => []
        upgrade(t: address, h: bytes32) where msg::sender == m_admin : throw 1 => [ evm::upgradeTo(t, h) ]
    }}
    m_admin: address {{ in constructor(admin) => admin }}
    m_box: Big {{}}
}}
"#,
            fields.join(", ")
        );
        let project = generate("wide-schema", &src, "target: evm\nevm:\n  uups_entities: [Probe]\n  allow_constructor_payable: false");
        let text = read_all(&project.out.join("src"), "sol");
        assert!(text.contains(&format!(":0:{}:struct:m_box:Big;", words * 32)), "{words} words:\n{text}");
    }
}

// ---------------------------------------------------------------------------

/// Over bare numbers solc folds `(10 / 3) * 3` to 10 and `(255 + 1) - 1` to 255.
const LITERALS: &str = r#"
entity Calc {
    routes {
        #[factory_only] constructor() => []
        view round() -> U256 => [ return((10 / 3) * 3) ]
        view toward_zero() -> i256 => [ return((-7 / 2) * 2) ]
        view narrow() -> u8 => [ return(((255 as u8) + 1) - 1) ]
        view compared() -> bool => [ return((7 as u8) / 2 == 3) ]
    }
}
test "rounds" for Calc {
    call constructor()
    call round()
    expect return 9
    call toward_zero()
    expect return -6
    call compared()
    expect return true
}
test "overflows" for Calc {
    call constructor()
    call narrow()
    expect panic 0x11
}
"#;

#[test]
fn literal_operands_keep_their_type_on_evm() {
    if let Some(log) = forge("literal-operands", LITERALS) {
        assert_verdicts(&log, 2, 0);
    }
}

// ---------------------------------------------------------------------------
// `==` on `Option` values
// ---------------------------------------------------------------------------

/// No declaration mentions these `Option` types: only the checked expression
/// knows them, and the transpiler panicked for want of the payload type.
const OPTION_EQ: &str = r#"
enum Item { Data(u8), Empty }
enum Option_Kind { Low, High }
record Cell { n: u8 }
record Option_Row { a: u8 }
pure fn copy(x: u8) -> u8 { x }
pure fn same(x: u16, y: u16) -> bool { some(x + 1) == some(y + 1) }

entity Probe {
    enum Shade { Dark(u8), Light }
    record Pair { a: u8, b: u8 }
    routes {
        #[factory_only] constructor() => []
        view sums(x: u8, y: u8) -> bool => [ return(some(x + 1) == some(y + 1)) ]
        view differ(x: u8, y: u8) -> bool => [ return(some(x + 1) != some(y + 1)) ]
        view casts(x: u8, y: u8) -> bool => [ return(some(x as u64) == some(y as u64)) ]
        view calls(x: u8, y: u8) -> bool => [ return(some(copy(x)) == some(copy(y))) ]
        view texts(x: String) -> bool => [ return(some(x) == some("abc")) ]
        view arrays(x: u8, y: u8) -> bool => [ return(some(array(x)) == some(array(y))) ]
        view nested(x: u8, y: u8) -> bool => [ return(some(some(x + 1)) == some(some(y + 1))) ]
        view signed(x: i256, y: i256) -> bool => [ return(some(x) == some(y)) ]
        view sigs(x: bytes4, y: bytes4) -> bool => [ return(some(x) == some(y)) ]
        view items(x: u8, y: u8) -> bool => [ return(some(Item::Data(x)) == some(Item::Data(y))) ]
        view cells(x: u8, y: u8) -> bool => [ return(some(Cell { n: x }) == some(Cell { n: y })) ]
        view pairs(x: u8, y: u8) -> bool => [ return(some(Pair { a: 1, b: x }) == some(Pair { a: 1, b: y })) ]
        view shades(x: u8, y: u8) -> bool => [ return(some(Shade::Dark(x)) == some(Shade::Dark(y))) ]
        view pair_lists(x: u8, y: u8) -> bool => [ return(some(array(Pair { a: 1, b: x })) == some(array(Pair { a: 1, b: y }))) ]
        view pure_fns(x: u16, y: u16) -> bool => [ return(same(x, y)) ]
        view row(x: u8) -> bool => [ return(Option_Row { a: x } == Option_Row { a: 1 }) ]
        view count(x: u32) -> u32 => [ return(x) ]
        view kind() -> bool => [ return(m_kind == Option_Kind::Low) ]
    }
    m_kind: Option_Kind {}
}
"#;

#[test]
fn option_values_compare_whatever_their_payload() {
    let mut src = OPTION_EQ.to_owned();
    let mut check = |title: &str, call: &str, expected: bool| {
        src.push_str(&format!(
            "test \"{title}\" for Probe {{\n    call constructor()\n    call {call}\n    expect return {expected}\n}}\n"
        ));
    };
    let views = [
        "sums", "casts", "calls", "arrays", "nested", "signed", "items", "cells", "pairs", "shades", "pair_lists", "pure_fns",
    ];
    for view in views {
        check(&format!("{view} equal"), &format!("{view}(7, 7)"), true);
        check(&format!("{view} differ"), &format!("{view}(7, 8)"), false);
    }
    check("not equal", "differ(7, 8)", true);
    check("not differ", "differ(7, 7)", false);
    check("same selector", "sigs(0x12345678, 0x12345678)", true);
    check("other selector", "sigs(0x12345678, 0x12345679)", false);
    check("same text", "texts(\"abc\")", true);
    check("other text", "texts(\"abd\")", false);
    // Source types spelled like an `Option` carrier are not one.
    check("record named Option_Row", "row(1)", true);
    check("another Option_Row", "row(2)", false);
    check("unit enum named Option_Kind", "kind()", true);
    // Types only a specification mentions.
    src.push_str(
        r#"
test "in a predicate" for Probe {
    call constructor()
    call count(3)
    expect some(result * 2) == some(result + 3)
    expect some(array(result)) != some(array(result + 1))
}
property "in an assumption" (x: u32) for Probe {
    assume some(x as u128) != some(7 as u128)
    call constructor()
    call count(x)
    expect return x
}
"#,
    );
    if let Some(log) = forge("option-eq", &src) {
        assert_verdicts(&log, 2 * views.len() + 11, 0);
    }
}

// ---------------------------------------------------------------------------
// Payload enums whose payload is a declared type
// ---------------------------------------------------------------------------

const NESTED_ENUMS: &str = r#"
enum Inner { A(U256), B }
enum Unit { Low, High }
record Cell { n: u8, m: U256 }
enum Outer { XX, YY(Inner), ZZ(Unit), RR(Cell), OO(Option<Inner>), VV(Vec<Inner>) }

entity Probe {
    enum Inner { Off, On(u8, u8) }
    enum Local { None_, Some_(Inner) }
    routes {
        #[factory_only] constructor() => []
        save(x: u8) => []
        view tail() -> U256 => [ return(m_tail) ]
        view read() -> u8 => [ let z = match m_box { Local::Some_(i) => { match i { Inner::On(a, b) => a + b, _ => 98 } }, _ => 99 }; return(z) ]
        view same(x: u8, y: u8) -> bool => [ return(Local::Some_(Inner::On(1, x)) == Local::Some_(Inner::On(1, y))) ]
    }
    m_box: Local { in save(x) => Local::Some_(Inner::On(x, 1)) }
    m_tail: U256 {}
}

entity Wide {
    routes {
        #[factory_only] constructor() => []
        save(x: U256) => []
        unit() => []
        view tail() -> U256 => [ return(m_tail) ]
        view read() -> U256 => [ let z = match m_box { Outer::YY(i) => { match i { Inner::A(v) => v, _ => 98 } }, _ => 99 }; return(z) ]
        view high() -> bool => [ let z = match m_box { Outer::ZZ(u) => u == Unit::High, _ => false }; return(z) ]
        view same(x: U256, y: U256) -> bool => [ return(Outer::YY(Inner::A(x)) == Outer::YY(Inner::A(y))) ]
        view cells(x: u8, y: u8) -> bool => [ return(Outer::RR(Cell { n: x, m: 1 }) == Outer::RR(Cell { n: y, m: 1 })) ]
        view options(x: U256, y: U256) -> bool => [ return(Outer::OO(some(Inner::A(x))) == Outer::OO(some(Inner::A(y)))) ]
        view lists(x: U256, y: U256) -> bool => [ return(Outer::VV(array(Inner::A(x))) == Outer::VV(array(Inner::A(y)))) ]
    }
    m_box: Outer { in save(x) => Outer::YY(Inner::A(x)) in unit() => Outer::ZZ(Unit::High) }
    m_tail: U256 {}
}

test "entity types: store and read" for Probe {
    call constructor()
    call read()
    expect return 99
    call save(4)
    call read()
    expect return 5
}
test "entity types: equality" for Probe {
    call constructor()
    call same(2, 2)
    expect return true
    call same(2, 3)
    expect return false
}
test "entity types: the slot behind" for Probe with { m_tail: 42 } {
    call tail()
    expect return 42
    call read()
    expect return 99
}
test "program types: store and read" for Wide {
    call constructor()
    call save(7)
    call read()
    expect return 7
    call unit()
    call high()
    expect return true
}
test "program types: equality" for Wide {
    call constructor()
    call same(2, 2)
    expect return true
    call same(2, 3)
    expect return false
    call cells(2, 3)
    expect return false
    call options(2, 2)
    expect return true
    call options(2, 3)
    expect return false
    call lists(2, 2)
    expect return true
    call lists(2, 3)
    expect return false
}
test "program types: the slot behind" for Wide with { m_tail: 42 } {
    call tail()
    expect return 42
    call read()
    expect return 99
}
"#;

#[test]
fn a_payload_enum_holds_declared_types() {
    if let Some(log) = forge("nested-enums", NESTED_ENUMS) {
        assert_verdicts(&log, 6, 0);
    }
}

/// Building one variant zeroes the slots of the others: with the entity's own
/// `Inner`, not the program enum it hides.
const HIDDEN_ENUM_ZERO: &str = r#"
enum Inner { A(U256), B }
entity Probe {
    enum Inner { Off, On(u8, u8) }
    enum Local { Has(Inner), Empty }
    routes {
        #[factory_only] constructor() => []
        clear() => []
        view empty() -> bool => [ return(m_box == Local::Empty) ]
    }
    m_box: Local { in clear() => Local::Empty }
}
test "unused slots" for Probe {
    call constructor()
    call clear()
    call empty()
    expect return true
}
"#;

#[test]
fn an_unused_enum_slot_is_zero_in_the_enums_own_scope() {
    if let Some(log) = forge("hidden-enum-zero", HIDDEN_ENUM_ZERO) {
        assert_verdicts(&log, 1, 0);
    }
}

// ---------------------------------------------------------------------------
// Checks on values of declared types in a test contract
// ---------------------------------------------------------------------------

const DECLARED_TYPES: &str = "
    enum Inner { A(U256, bool), B, C(String) }
    record Cell { n: u8, m: bool }
    enum Unit { Low, High }
    enum Outer { X, Y(Inner), Z(Cell) }
    record Holder { e: Inner, k: u8 }
";

/// `body` with the types declared by the program, then by the entity: a test
/// contract names the second kind `Probe.Inner`, `Probe.Inner_Tag`,
/// `Probe.Option_Cell`.
fn forge_in_both_scopes(stem: &str, body: &str, passed: usize, failed: usize) {
    for (scope, src) in in_both_scopes(DECLARED_TYPES, body) {
        if let Some(log) = forge(&format!("{stem}-{scope}"), &src) {
            assert_verdicts(&log, passed, failed);
        }
    }
}

fn in_both_scopes(types: &str, body: &str) -> [(&'static str, String); 2] {
    [
        ("program", format!("{types}\n{}", body.replace("/*types*/", ""))),
        ("entity", body.replace("/*types*/", types)),
    ]
}

const STATE_CHECKS: &str = r#"
entity Probe {
    /*types*/
    routes {
        #[factory_only] constructor() => []
        put(o: Inner) => []
        nest(o: Outer) => []
        wrap(o: Option<Inner>) => []
        unit(o: Option<Unit>) => []
        row(k: u8, o: Inner) => []
    }
    m_enum: Inner { in put(o) => o }
    m_outer: Outer { in nest(o) => o }
    m_opt: Option<Inner> { in wrap(o) => o }
    m_unit: Option<Unit> { in unit(o) => o }
    m_holder: Holder { in put(o) => Holder { e: o, k: 1 } }
    m_rows: HashMap<u8, Inner> { in row(k, o) => m_rows.insert(k, o) }
}
test "enum" for Probe {
    let v = Inner::A(5, false)
    call constructor()
    expect state { m_enum: Inner::A(0, false) }
    call put(Inner::A(3, true))
    expect state { m_enum: Inner::A(3, true), m_holder.e: Inner::A(3, true) }
    call put(Inner::B)
    expect state { m_enum: Inner::B }
    call put(Inner::C("x"))
    expect state { m_enum: Inner::C("x") }
    call put(v)
    expect state { m_enum: v }
}
test "nested enum" for Probe {
    call constructor()
    call nest(Outer::Y(Inner::A(3, true)))
    expect state { m_outer: Outer::Y(Inner::A(3, true)) }
    call nest(Outer::Z(Cell { n: 1, m: true }))
    expect state { m_outer: Outer::Z(Cell { n: 1, m: true }) }
}
test "option" for Probe {
    let v = some(Inner::A(4, true))
    call constructor()
    expect state { m_opt: none, m_unit: none }
    call wrap(some(Inner::A(3, true)))
    expect state { m_opt: some(Inner::A(3, true)) }
    call wrap(v)
    expect state { m_opt: v }
    call wrap(none)
    expect state { m_opt: none }
    call unit(some(Unit::High))
    expect state { m_unit: some(Unit::High) }
}
test "map value" for Probe {
    call constructor()
    call row(1, Inner::A(3, true))
    expect state { m_rows[1]: Inner::A(3, true) }
    expect state { m_rows: { 1 => Inner::A(3, true) } }
}
test "wrong payload" for Probe {
    call constructor()
    call put(Inner::A(3, true))
    expect state { m_enum: Inner::A(4, true) }
}
test "wrong variant" for Probe {
    call constructor()
    call put(Inner::A(0, false))
    expect state { m_enum: Inner::B }
}
test "wrong nested payload" for Probe {
    call constructor()
    call nest(Outer::Y(Inner::A(3, true)))
    expect state { m_outer: Outer::Y(Inner::A(4, true)) }
}
test "wrong option" for Probe {
    let v = some(Inner::A(4, true))
    call constructor()
    call wrap(some(Inner::A(3, true)))
    expect state { m_opt: v }
}
test "wrong map value" for Probe {
    call constructor()
    call row(1, Inner::A(3, true))
    expect state { m_rows[1]: Inner::B }
}
"#;

#[test]
fn a_state_check_reads_a_payload_enum() {
    forge_in_both_scopes("state-checks", STATE_CHECKS, 4, 5);
}

#[test]
fn a_return_check_names_declared_types() {
    let values = [
        ("inner", "Inner", "Inner::A(3, true)", "Inner::A(4, true)"),
        ("bare", "Inner", "Inner::B", "Inner::A(4, true)"),
        ("outer", "Outer", "Outer::Y(Inner::A(3, true))", "Outer::X"),
        ("unit", "Unit", "Unit::High", "Unit::Low"),
        ("opt_inner", "Option<Inner>", "some(Inner::A(3, true))", "some(Inner::B)"),
        ("opt_cell", "Option<Cell>", "some(Cell { n: 3, m: true })", "some(Cell { n: 4, m: true })"),
        ("opt_unit", "Option<Unit>", "some(Unit::High)", "some(Unit::Low)"),
        ("opt_opt", "Option<Option<Cell>>", "some(some(Cell { n: 3, m: true }))", "some(some(Cell { n: 3, m: false }))"),
        ("cells", "Vec<Cell>", "array(Cell { n: 3, m: true })", "array(Cell { n: 4, m: true })"),
        ("inners", "Vec<Inner>", "array(Inner::A(3, true))", "array(Inner::B)"),
        ("units", "Vec<Unit>", "array(Unit::High)", "array(Unit::Low)"),
        (
            "tuple",
            "(u8, Option<Cell>, Inner)",
            "(1, some(Cell { n: 3, m: true }), Inner::B)",
            "(1, some(Cell { n: 3, m: true }), Inner::A(1, true))",
        ),
    ];
    let mut routes = String::new();
    let mut tests = String::new();
    let mut failed = 0;
    for (name, ty, value, other) in values {
        let tuple = name == "tuple";
        let ret = if tuple { value.to_owned() } else { format!("({value})") };
        routes.push_str(&format!("        view {name}() -> {ty} => [ return{ret} ]\n"));
        let mut test = |title: String, check: String| {
            tests.push_str(&format!("test \"{title}\" for Probe {{\n    call constructor()\n    call {name}()\n    {check}\n}}\n"));
        };
        test(format!("{name} returned"), format!("expect return {value}"));
        test(format!("{name} not returned"), format!("expect return {other}"));
        failed += 1;
        if !tuple {
            test(format!("{name} equal"), format!("expect result == {value}"));
            test(format!("{name} not equal"), format!("expect result == {other}"));
            failed += 1;
        }
    }
    let body = format!(
        r#"
entity Probe {{
    /*types*/
    routes {{
        #[factory_only] constructor() => []
{routes}
        put(o: Holder) => []
        view held() -> Option<Holder> => [ return(some(m_holder)) ]
    }}
    m_holder: Holder {{ in put(o) => o }}
}}
{tests}
property "a declared type round-trips" (a: U256, b: u8) for Probe {{
    let v = Holder {{ e: Inner::A(a, true), k: b }}
    call constructor()
    call put(v)
    call held()
    expect return some(v)
    expect result == some(v)
}}
"#
    );
    forge_in_both_scopes("return-checks", &body, failed + 1, failed);
}

// ---------------------------------------------------------------------------
// Types that contain themselves
// ---------------------------------------------------------------------------

const ROW_TYPES: &str = "
    enum Inner { A, B(U256) }
    enum Unit { Low, High }
    record Cell { n: u8, m: U256 }
    record Rows { cells: Vec<Cell>, inners: Vec<Inner>, units: Vec<Unit>, words: Vec<u8>, k: u8 }
    record Sheet { rows: Rows, k: u8 }
";

/// The value the source's `/*rows x*/` stands for.
fn rows(x: &str) -> String {
    format!(
        "Rows {{ cells: array(Cell {{ n: {x}, m: 2 }}, Cell {{ n: 9, m: 3 }}), inners: array(Inner::B(5)), \
         units: array(Unit::High), words: array({x}, {x}), k: {x} }}"
    )
}

const RECORD_ROWS: &str = r#"
entity Probe {
    /*types*/
    routes {
        #[factory_only] constructor() => []
        put(x: u8) => []
        shrink(x: u8) => []
        bump() => []
        set(r: Rows) => []
        view size() -> usize => [ return(m_rows.cells.len()) ]
        view key() -> u8 => [ return(m_rows.k) ]
        view second() -> u8 => [ return(m_rows.cells[1].n) ]
        view inner() -> Inner => [ return(m_rows.inners[0]) ]
        view whole() -> Rows => [ return(m_rows) ]
        view nested() -> u8 => [ return(m_sheet.rows.cells[1].n + m_sheet.k) ]
        view empty() -> usize => [ return(m_empty.rows.cells.len() + m_empty.rows.inners.len()) ]
        view preset() -> u8 => [ return(m_preset.cells[1].n + m_preset.k) ]
    }
    m_empty: Sheet {}
    m_preset: Rows = (/*rows 7*/) {}
    m_rows: Rows {
        in put(x) => /*rows x*/
        in shrink(x) => Rows { cells: array(Cell { n: x, m: 1 }), inners: array(), units: array(), words: array(), k: 0 }
        in bump() => Rows { cells: m_rows.cells, inners: m_rows.inners, units: m_rows.units, words: m_rows.words, k: m_rows.k + 1 }
        in set(r) => r
    }
    m_sheet: Sheet { in put(x) => Sheet { rows: /*rows x*/, k: x } }
}
test "the defaults" for Probe {
    call constructor()
    call size() expect return 0
    call empty() expect return 0
    call preset() expect return 16
}
test "written, copied and shrunk" for Probe {
    call constructor()
    call put(3)
    call size() expect return 2
    call second() expect return 9
    call inner() expect return Inner::B(5)
    call nested() expect return 12
    call bump()
    call key() expect return 4
    call second() expect return 9
    call shrink(1)
    call size() expect return 1
    call key() expect return 0
}
test "wrong element" for Probe {
    call constructor()
    call put(3)
    call second() expect return 8
}
"#;

/// A record holding a `Vec` of records or enums printed its empty default as
/// `Rows({cells: , ..})`. Such a record is stored field by field, which the
/// legacy solc pipeline accepts too.
#[test]
fn a_record_holds_a_vec_of_records() {
    let body = RECORD_ROWS.replace("/*rows x*/", &rows("x")).replace("/*rows 7*/", &rows("7"));
    for (scope, src) in in_both_scopes(ROW_TYPES, &body) {
        for (pipeline, settings) in [("ir", "target: evm"), ("legacy", "target: evm\nfoundry: { via_ir: false }")] {
            if let Some(log) = forge_with(&format!("record-rows-{scope}-{pipeline}"), &src, settings) {
                assert_verdicts(&log, 2, 1);
            }
        }
    }
}

fn target_errors(src: &str, target: Target) -> Vec<(&'static str, String)> {
    let program = ProgramParser::new().parse(src).expect("parses");
    let universal = validate(&program);
    assert!(universal.iter().all(|d| d.severity != Severity::Error), "{src}: {universal:?}");
    check_target_compat(&program, target, true)
        .into_iter()
        .filter(|d| d.severity == Severity::Error)
        .map(|d| (d.code, d.message))
        .collect()
}

#[test]
fn a_type_that_contains_itself_is_refused_on_solidity_only() {
    let entity = |own: &str, ty: &str| {
        format!("entity P {{ {own} routes {{ #[factory_only] constructor() => [] set() => [] }} m_a: u8 {{ in set() => 1 }} m_t: {ty} {{}} }}")
    };
    // (program types, entity types, member type, the cycle)
    for (program, own, ty, cycle) in [
        ("enum Tree { Leaf, Node(Tree) }", "", "Tree", "program: Tree "),
        ("enum Tree { Leaf, Node(Option<Tree>) }", "", "Tree", "program: Tree "),
        ("record Link { next: Option<Link> }", "", "Link", "program: Link "),
        ("record Row { e: Kind } enum Kind { X, Y(Row) }", "", "Row", "Row"),
        ("type T = Option<Tree> enum Tree { Leaf, Node(T) }", "", "Tree", "program: Tree "),
        ("", "enum Tree { Leaf, Node(Tree) }", "Tree", "entity 'P': Tree "),
    ] {
        let src = format!("{program}\n{}", entity(own, ty));
        let errors = target_errors(&src, Target::Evm);
        assert_eq!(errors.len(), 1, "{src}: {errors:?}");
        assert!(errors[0].0 == "X01" && errors[0].1.contains(cycle), "{src}: {errors:?}");
        assert_eq!(target_errors(&src, Target::Lean), [], "{src}");
    }
    // A `Vec` holds its elements elsewhere; an entity's type that hides a
    // program name does not close the program type's cycle.
    for (program, own, ty) in [
        ("enum Tree { Leaf, Node(Vec<Tree>) }", "", "Tree"),
        ("record A { b: B } record B { n: u8 }", "record B { a: Option<A> }", "u8"),
    ] {
        let src = format!("{program}\n{}", entity(own, ty));
        assert_eq!(target_errors(&src, Target::Evm), [], "{src}");
    }
}

#[test]
fn a_state_check_of_an_enum_with_a_vec_payload_is_refused() {
    let src = r#"
enum List { Nil, Of(Vec<u8>, u8) }
entity P { routes { #[factory_only] constructor() => [] put(x: u8) => [] } m_l: List { in put(x) => List::Of(array(x), x) } }
test "t" for P { call constructor() call put(1) expect state { m_l: List::Of(array(1), 1) } }
"#;
    let errors = target_errors(src, Target::Evm);
    assert!(errors.len() == 1 && errors[0].0 == "T39", "{errors:?}");
}

// ---------------------------------------------------------------------------
// Storage layout of `Option` and of payload enums in it
// ---------------------------------------------------------------------------

const PINS: &str = r#"
enum Pair { Nothing, Both(U256, U256) }

entity Wide {
    routes {
        #[factory_only] constructor() => []
        view tail() -> U256 => [ return(m_tail) ]
        view boxed() -> U256 => [ let z = match m_box { some(v) => v, none => 0 }; return(z) ]
    }
    m_box: Option<U256> = some(17 as U256) {}
    m_tail: U256 {}
}
entity Nested {
    routes {
        #[factory_only] constructor() => []
        view tail() -> U256 => [ return(m_tail) ]
    }
    m_pair: Option<Pair> {}
    m_tail: U256 {}
}
test "the slot after an Option" for Wide with { m_tail: 42 } {
    call tail()
    expect return 42
    call boxed()
    expect return 17
}
test "the pin does not land inside the Option" for Wide with { m_tail: 42 } {
    call tail()
    expect return 0
}
test "the slot after an Option of a payload enum" for Nested with { m_tail: 42 } {
    call tail()
    expect return 42
}
"#;

#[test]
fn a_pin_lands_behind_an_option() {
    if let Some(log) = forge("option-layout", PINS) {
        assert_verdicts(&log, 2, 1);
    }
}

// ---------------------------------------------------------------------------
// Foundry harness: names of generated locals
// ---------------------------------------------------------------------------

/// `inspect(7)` returns 7. Both `let`s have the name of a local the harness
/// declares for that result, so an expectation of 8 used to hold.
const RETURN_LOCALS: &str = r#"
entity Probe {
    routes {
        #[factory_only] constructor() => []
        view inspect(x: U256) -> U256 => [ return(x) ]
    }
}
test "one underscore" for Probe {
    let _ret_1: U256 = 8
    call inspect(7)
    expect return _ret_1
}
test "two underscores" for Probe {
    let __ret_1: U256 = 8
    call inspect(7)
    expect return __ret_1
}
test "apart from each other" for Probe {
    let _ret_1: U256 = 7
    let __ret_1: U256 = 8
    let _cam_mask: U256 = 9
    let __cam_mask: U256 = 9
    call inspect(7)
    expect return _ret_1
    call inspect(_cam_mask)
    expect return __cam_mask
}
"#;

#[test]
fn a_test_let_does_not_name_a_harness_local() {
    if let Some(log) = forge("harness-locals", RETURN_LOCALS) {
        assert_verdicts(&log, 1, 2);
    }
}

// ---------------------------------------------------------------------------
// Foundry harness: `bytesN` map keys in a pin
// ---------------------------------------------------------------------------

const BYTES_KEYS: &str = r#"
entity Probe {
    routes {
        #[factory_only] constructor() => []
        view count() -> usize => [ return(m_data.len()) ]
        view at(k: bytes4) -> U256 => [ return(m_data[k]) ]
        view wide(k: bytes32) -> U256 => [ return(m_wide[k]) ]
        view keys() -> usize => [ return(m_wide.len()) ]
    }
    m_data: HashMap<bytes4, U256> {}
    m_wide: HashMap<bytes32, U256> {}
}
test "short and full-width keys" for Probe with {
    m_data: { 0x12345678 => 4, 0x11223344 => 5 },
    m_wide: { 0x00000000000000000000000000000000000000000000000000000000000000b2 => 6 }
} {
    call count()
    expect return 2
    call at(0x11223344)
    expect return 5
    call keys()
    expect return 1
    call wide(0x00000000000000000000000000000000000000000000000000000000000000b2)
    expect return 6
}
"#;

#[test]
fn a_pin_of_an_iterated_map_takes_bytes_n_keys() {
    if let Some(log) = forge("bytes-n-keys", BYTES_KEYS) {
        assert_verdicts(&log, 1, 0);
    }
}

// ---------------------------------------------------------------------------
// Foundry harness: `ctx { msg::sender: X }` of an invariant
// ---------------------------------------------------------------------------

/// `m_seen` turns true once a call comes from the pinned address and `m_other`
/// once one comes from anyone else.
const PINNED_SENDER: &str = r#"
entity Dial {
    routes {
        #[factory_only] constructor() => []
        tick() => []
    }
    m_seen: bool { in tick() => m_seen || msg::sender == 0x0000000000000000000000000000000000001234 }
    m_other: bool { in tick() => m_other || msg::sender != 0x0000000000000000000000000000000000001234 }
}
invariant "only the pinned sender" for Dial {
    ctx { msg::sender: 0x0000000000000000000000000000000000001234 }
    action tick() {}
    check !m_other
}
invariant "the pinned sender is seen" for Dial {
    ctx { msg::sender: 0x0000000000000000000000000000000000001234 }
    action tick() {}
    check !m_seen
}
invariant "only the pinned sender beside deploy" for Dial {
    deploy { 0x0000000000000000000000000000000000000033 }
    ctx { msg::sender: 0x0000000000000000000000000000000000001234 }
    action tick() {}
    check !m_other
}
"#;

/// Every file of the project under `sub` with extension `ext`.
fn read_all(root: &std::path::Path, ext: &str) -> String {
    let mut text = String::new();
    let mut dirs = vec![root.to_path_buf()];
    while let Some(d) = dirs.pop() {
        for entry in std::fs::read_dir(&d).unwrap_or_else(|e| panic!("{}: {e}", d.display())) {
            let p = entry.unwrap().path();
            if p.is_dir() {
                dirs.push(p);
            } else if p.extension().is_some_and(|x| x == ext) {
                text.push_str(&std::fs::read_to_string(p).unwrap());
            }
        }
    }
    text
}

#[test]
fn a_pinned_invariant_sender_sends_the_actions() {
    let project = generate("pinned-sender-text", PINNED_SENDER, "target: evm");
    let sol = read_all(&project.out.join("test"), "sol");
    // `deploy { … }` keeps the pin out of the pool, so it is named directly.
    assert_eq!(sol.matches("vm.prank(msg.sender);").count(), 2, "{sol}");
    assert!(sol.contains("vm.prank(address(uint160(uint256(0x0000000000000000000000000000000000000000000000000000000000001234))));"), "{sol}");
    drop(project);
    if let Some(log) = forge("pinned-sender", PINNED_SENDER) {
        assert_verdicts(&log, 2, 1);
    }
}

/// Several instances: the caller the invariant names reaches each of them.
/// The handler's own address used to, so `senders` and the pin named callers
/// no contract saw.
#[test]
fn a_multi_entity_invariant_sends_from_its_senders() {
    const A: &str = "0x0000000000000000000000000000000000001234";
    const B: &str = "0x0000000000000000000000000000000000005678";
    let mut src = String::from(
        r#"
entity Dial {
    routes {
        #[factory_only] constructor() => []
        tick() => []
        #[payable] pay() => []
        boom() => []
    }
    m_seen: address { in tick() => msg::sender in pay() => msg::sender }
    m_n: U256 { in tick() => m_n + 1 in pay() => m_n + msg::value in boom() => 99 }
}
entity Other {
    routes { #[factory_only] constructor() => [] tock() => [] }
    m_seen: address { in tock() => msg::sender }
    m_n: U256 { in tock() => 1 }
}
"#,
    );
    let mut add = |name: &str, setup: &str, actions: &str, check: &str| {
        let actions: String = actions.split(' ').map(|a| format!("    action {a}() {{}}\n")).collect();
        src.push_str(&format!("invariant \"{name}\" for {{ d: Dial, o: Other }} {{\n    {setup}\n{actions}    check {check}\n}}\n"));
    };
    let seen = |who: &str, inst: &str| format!("{inst}.m_n == 0 || {inst}.m_seen == {who}");
    // Hold.
    add("pool reaches d", &format!("senders {{ {A} }}"), "d.tick o.tock", &seen(A, "d"));
    add("pool reaches o", &format!("senders {{ {A} }}"), "d.tick o.tock", &seen(A, "o"));
    add("pin", &format!("ctx {{ msg::sender: {A} }}"), "d.tick", &seen(A, "d"));
    add("excluded sender", &format!("senders {{ {A}, {B} }}\n    exclude senders {{ {B} }}"), "d.tick", &seen(A, "d"));
    add("excluded route", "exclude selectors { boom }", "d.tick d.boom", "d.m_n != 99 || d.m_seen != 0x0000000000000000000000000000000000000000");
    add("value from the pool", &format!("senders {{ {A} }}\n    ctx {{ msg::value: 5 }}"), "d.pay", &seen(A, "d"));
    // Fail: each action does run, and both senders take part.
    add("no other", &format!("senders {{ {A} }}"), "d.tick", "d.m_n == 0");
    add("both senders", &format!("senders {{ {A}, {B} }}"), "d.tick", &seen(A, "d"));
    add("value arrives", &format!("senders {{ {A} }}\n    ctx {{ msg::value: 5 }}"), "d.pay", "d.m_n == 0");
    if let Some(log) = forge("multi-senders", &src) {
        assert_verdicts(&log, 6, 3);
    }
}

// ---------------------------------------------------------------------------
// Lean
// ---------------------------------------------------------------------------

const LEAN: &str = "target: lean\nlean:\n  numerics: overflow-panic\n  proof_helpers: false";

fn spec(project: &Project) -> String {
    let dir = project.out.join("Cambrian/Generated");
    let file = std::fs::read_dir(&dir)
        .unwrap()
        .map(|e| e.unwrap().path())
        .find(|p| p.to_string_lossy().ends_with("Spec.lean"))
        .expect("a Spec.lean file");
    std::fs::read_to_string(file).unwrap()
}

/// Under `CAMBRIAN_TEST_LEAN_BUILD=1`: the project builds and every statement
/// of its specification holds by evaluation.
fn assert_statements_hold(project: &Project) {
    if !tools::env_flag("CAMBRIAN_TEST_LEAN_BUILD") || !tools::has_lake() {
        return;
    }
    let run = |args: &[&str]| {
        let o = Command::new("lake").args(args).current_dir(&project.out).output().unwrap();
        let log = format!("{}{}", String::from_utf8_lossy(&o.stdout), String::from_utf8_lossy(&o.stderr));
        assert!(o.status.success(), "lake {args:?} failed:\n{log}");
    };
    run(&["build"]);
    let text = spec(project);
    assert!(text.contains(":= by sorry"), "{text}");
    let proved = text.replace(":= by sorry", ":= by first | rfl | exact ⟨rfl, rfl⟩ | (intros; rfl) | decide");
    std::fs::write(project.out.join("Proved.lean"), proved).unwrap();
    // Strict: a name the statement does not bind is an error, not a parameter.
    run(&["env", "lean", "-DautoImplicit=false", "Proved.lean"]);
}

const SIGNED_OPS: &str = r#"
entity Probe {
    routes {
        #[factory_only] constructor() => []
        view greater(x: i8, y: i8) -> bool => [ return((1 / x) > (y + 1)) ]
        view at_least(x: i8, i: U256) -> bool => [ return((1 / x) >= (array(x))[i]) ]
        view shifted(x: i8, s: usize) -> bool => [ return(x >> s == -2) ]
    }
}
test "greater: the left operand fails first" for Probe {
    call constructor()
    call greater(0, 127)
    expect panic 0x12
}
test "at least: the left operand fails first" for Probe {
    call constructor()
    call at_least(0, 1)
    expect panic 0x12
}
test "greater: equal operands" for Probe {
    call constructor()
    call greater(1, 0)
    expect return false
}
test "greater: a negative right operand" for Probe {
    call constructor()
    call greater(1, -2)
    expect return true
}
test "at least: equal operands" for Probe {
    call constructor()
    call at_least(1, 0)
    expect return true
}
test "a signed shift by a usize" for Probe {
    call constructor()
    call shifted(-3, 1)
    expect return true
}
"#;

#[test]
fn signed_comparisons_and_shifts_match_evm() {
    if let Some(log) = forge("signed-ops", SIGNED_OPS) {
        assert_verdicts(&log, 6, 0);
    }
    assert_statements_hold(&generate("signed-ops-lean", SIGNED_OPS, LEAN));
}

/// `String.len` is the UTF-8 byte count on both targets.
const STRING_LEN: &str = r#"
entity Probe {
    routes {
        #[factory_only] constructor() => []
        view inspect(s: String) -> U256 => [ return(s.len()) ]
    }
}
test "bytes, not characters" for Probe {
    call constructor()
    call inspect("é")
    expect return 2
    call inspect("ab")
    expect return 2
}
"#;

#[test]
fn string_len_counts_bytes_on_both_targets() {
    if let Some(log) = forge("string-len", STRING_LEN) {
        assert_verdicts(&log, 1, 0);
    }
    assert_statements_hold(&generate("string-len-lean", STRING_LEN, LEAN));
}

const SPEC_NAMES: &str = r#"
entity Probe {
    routes {
        #[factory_only] constructor() => []
        view total(x: U256) -> U256 => [ return(x) ]
        view partial(x: U256) -> U256 => [ return(49 / x) ]
    }
}
test "the names of a total view call" for Probe {
    let w_view: U256 = 7
    let _result_0: U256 = 7
    let __e0: U256 = 7
    call total(w_view)
    expect return w_view
    call total(_result_0)
    expect return __e0
}
test "the names of a view call that can fail" for Probe {
    let pair: U256 = 7
    call partial(pair)
    expect return pair
}
"#;

#[test]
fn a_test_let_does_not_name_a_spec_binder() {
    if let Some(log) = forge("spec-names", SPEC_NAMES) {
        assert_verdicts(&log, 2, 0);
    }
    let project = generate("spec-names-lean", SPEC_NAMES, LEAN);
    let text = spec(&project);
    for name in ["w_view'", "_result_0'", "__e0'", "pair'"] {
        assert!(text.contains(&format!("let {name} :=")), "missing `{name}`:\n{text}");
    }
    assert_statements_hold(&project);
}

fn checks_before_throw(kept: u8) -> String {
    format!(
        r#"
entity Probe {{
    routes {{
        #[factory_only] constructor() => []
        put(x: U256) => []
        checked(x: U256) where x > 0 : throw 17 => []
    }}
    m_data: U256 {{ in put(x) => x in checked(x) => x }}
}}
test "observe" for Probe {{
    call put(3)
    call checked(0)
    expect state {{ m_data: {kept} }}
    expect throw 17
}}
"#
    )
}

/// A check written between the call and its `expect throw` is part of the
/// statement: it used to land in the success branch, which the throw closes.
#[test]
fn a_check_before_expect_throw_is_kept() {
    for (kept, passed, failed) in [(3, 1, 0), (4, 0, 1)] {
        let src = checks_before_throw(kept);
        if let Some(log) = forge("before-throw", &src) {
            assert_verdicts(&log, passed, failed);
        }
        let project = generate("before-throw-lean", &src, LEAN);
        let text = spec(&project);
        let error_arm = text.split("| .error").nth(1).and_then(|t| t.split("| .ok").next()).expect("an error arm");
        assert!(error_arm.contains(&format!("m_data = ({kept} : Cambrian.U256)")), "{text}");
        if failed == 0 {
            assert_statements_hold(&project);
        }
    }
}

fn let_keyed_pins(key: u8) -> String {
    format!(
        r#"
entity Probe {{
    routes {{
        #[factory_only] constructor() => []
        view at(k: U256) -> U256 => [ return(m_data[k]) ]
        view total() -> U256 => [ return(m_list.len() as U256) ]
        view first() -> U256 => [ return(m_n) ]
    }}
    m_n: U256 {{}}
    m_data: HashMap<U256, U256> {{}}
    m_list: HashMap<U256, U256> {{}}
}}
test "the key is the let" for Probe with {{ m_data: {{ a => 4 }} }} {{
    let a: U256 = {key}
    call at(1)
    expect return 4
}}
test "keys, a key list and a plain pin" for Probe with {{ m_n: 3, m_data: {{ a => 4, b => 5 }}, m_list: {{ a => 1, b => 1 }} }} {{
    let a: U256 = {key}
    let b: U256 = 2
    call at(1)
    expect return 4
    call first()
    expect return 3
}}
test "a let after a sys step" for Probe with {{ m_data: {{ a => 4 }} }} {{
    sys {{ now: {key} }}
    let a: U256 = sys::now
    call at(1)
    expect return 4
}}
property "a key and an assumption" (x: U256) for Probe with {{ m_data: {{ a => 4 }} }} {{
    let a: U256 = {key}
    assume x > 3
    call at(1)
    expect return 4
}}
"#
    )
}

/// A map pin with a key from a `let` follows that `let`. Written before it,
/// the key was a name Lean made a parameter of the statement ("for all `a`").
#[test]
fn a_map_pin_follows_the_let_of_its_key() {
    for (key, passed, failed) in [(1, 4, 0), (7, 0, 4)] {
        let src = let_keyed_pins(key);
        if let Some(log) = forge("let-keys", &src) {
            assert_verdicts(&log, passed, failed);
        }
        let project = generate("let-keys-lean", &src, LEAN);
        let text = spec(&project);
        let theorems: Vec<&str> = text.split("theorem ").skip(1).collect();
        assert_eq!(theorems.len(), 4, "{text}");
        for t in &theorems {
            let bound = t.find("let a := ").expect("the let");
            let pin = t.find("m_data := (Cambrian.AddressMap.insert").expect("the pin");
            assert!(bound < pin, "{t}");
        }
        if failed == 0 {
            assert_statements_hold(&project);
        }
    }
}

/// Builds `project` and checks `script`, Lean text appended to its imports.
fn lean_accepts(project: &Project, script: &str) {
    if !tools::env_flag("CAMBRIAN_TEST_LEAN_BUILD") || !tools::has_lake() {
        return;
    }
    let run = |args: &[&str]| {
        let o = Command::new("lake").args(args).current_dir(&project.out).output().unwrap();
        let log = format!("{}{}", String::from_utf8_lossy(&o.stdout), String::from_utf8_lossy(&o.stderr));
        assert!(o.status.success() && !(args[0] == "env" && log.contains("sorry")), "lake {args:?} failed:\n{log}");
    };
    run(&["build"]);
    std::fs::write(project.out.join("Script.lean"), script).unwrap();
    run(&["env", "lean", "-DautoImplicit=false", "Script.lean"]);
}

/// Lean proves the statements named in `hold` and refutes the others. A
/// statement's address premises are assumed; `defs` are its routes, to unfold.
fn assert_statements_decided(project: &Project, hold: &[&str], defs: &str) {
    let text = spec(project);
    let (head, body) = text.split_at(text.find("\ntheorem ").expect("a theorem"));
    let head = head.replacen(
        "namespace ",
        "deriving instance DecidableEq for Cambrian.Generated.Event\naxiom premise : ∀ a b, Cambrian.AddressPremise a b\n\nnamespace ",
        1,
    );
    let mut script = head;
    let mut seen = 0;
    for theorem in body.split("\ntheorem ").skip(1) {
        let (statement, _) = theorem.split_once(":= by").unwrap();
        let (name, statement) = statement.split_once(" :\n").unwrap();
        let premises = "(premise _ _) ".repeat(statement.matches("AddressPremise").count());
        let names = "cambrian_route_simp, cambrian_member_simp, cambrian_pre_simp, cambrian_except_simp, Cambrian.Effect.Matches, \
                     Cambrian.WorldState.directCalls, Cambrian.WorldState.logCall, Cambrian.MsgCtx.default, \
                     Cambrian.Generated.World.default, Cambrian.Generated.Storage.default, Id.run, bind, Except.bind, pure, Pure.pure, Except.pure";
        script.push_str(&format!("\ndef {name}.goal : Prop :=\n{statement}\n"));
        if hold.contains(&name) {
            seen += 1;
            let intros = "intro _; ".repeat(statement.matches("AddressPremise").count());
            script.push_str(&format!(
                "example : {name}.goal := by\n  unfold {name}.goal\n  {intros}first | rfl | decide +kernel | (simp [{names}, {defs}]; done)\n"
            ));
        } else {
            script.push_str(&format!(
                "example : ¬ {name}.goal := by\n  intro h\n  replace h := h {premises}\n  first\n    | exact absurd h (by decide +kernel)\n    \
                 | (have h2 : (_ : Cambrian.U256) = _ := h; revert h2; decide +kernel)\n    | (simp [{name}.goal, {names}, {defs}] at h; done)\n"
            ));
        }
    }
    assert_eq!(seen, hold.len(), "{text}");
    let end = text.rfind("\nend ").unwrap();
    script.push_str(&text[end..]);
    lean_accepts(project, &script);
}

const DEPLOY_EFFECTS: &str = r#"
entity Child {
    routes {
        #[factory_only] constructor(n: U256) => []
        ping() => []
    }
    m_n: U256 { in constructor(n) => n in ping() => 1 }
}
entity Probe {
    routes {
        #[factory_only] constructor() => []
        spawn() => [ deploy Child(7) ]
        both() => [ deploy Child(7) ping() ~> Child.address() ]
    }
}
test "right_deploy" for Probe { call spawn() expect effects [deploy Child(7)] }
test "right_run" for Probe { call both() expect effects [.., ~> Child.address()] }
test "right_both" for Probe { call both() expect effects [deploy Child(7), ~> Child.address()] }
test "wrong_dest" for Probe { call spawn() expect effects [~> Child.address()] }
test "wrong_open" for Probe { call spawn() expect effects [~> Child.address(), ..] }
test "wrong_twice" for Probe { call both() expect effects [~> Child.address(), ~> Child.address()] }
"#;

/// A deploy calls the factory, so `~> child` does not match it. Lean's log
/// names the new contract as the target, and took the deploy for a call to it.
#[test]
fn a_bare_destination_does_not_match_a_deploy() {
    if let Some(log) = forge("deploy-effects", DEPLOY_EFFECTS) {
        assert_verdicts(&log, 3, 3);
    }
    let project = generate("deploy-effects-lean", DEPLOY_EFFECTS, LEAN);
    let defs = "Routes.constructor, Routes.spawn, Routes.both, Child.Routes.constructor, Child.Routes.ping, \
                Cambrian.Generated.World.withProbe, Cambrian.Generated.World.withChild";
    assert_statements_decided(&project, &["right_deploy", "right_run", "right_both"], defs);
}

const SHARED_EVENTS: &str = r#"
entity Probe {
    event Note(n: U256);
    event Kind(n: U256);
    event Flag(n: U256);
    routes { #[factory_only] constructor() => [] demo() => [ emit Note(7); ] }
}
entity Other {
    event Note(value: U256);
    event Kind(n: u8);
    event Flag(indexed n: U256);
    routes { #[factory_only] constructor() => [] demo() => [ emit Note(7); emit Kind(7); emit Flag(7); ] }
}
test "right_sibling" for Probe { deploy p = Other() expect emit Note(7) call p.demo() }
test "right_own" for Probe { expect emit Note(7) call demo() }
test "wrong_value" for Probe { deploy p = Other() expect emit Note(8) call p.demo() }
test "wrong_type" for Probe { deploy p = Other() expect emit Kind(7) call p.demo() }
test "wrong_index" for Probe { deploy p = Other() expect emit Flag(7) call p.demo() }
"#;

/// `expect emit` compares logs: the name, the parameter types and which of them
/// are indexed. Lean asked for an event declared by the tested entity.
#[test]
fn an_expected_event_matches_by_signature() {
    if let Some(log) = forge("shared-events", SHARED_EVENTS) {
        assert_verdicts(&log, 2, 3);
    }
    let project = generate("shared-events-lean", SHARED_EVENTS, LEAN);
    assert_statements_decided(&project, &["right_sibling", "right_own"], "Routes.demo");
}

const MAP_ORDER: &str = r#"
pure fn digits(m: HashMap<U256, U256>) -> U256 { m.keys().fold(0, |a, k| a * 10 + k) }
entity Probe {
    routes {
        #[factory_only] constructor() => []
        put(k: U256, v: U256) => []
        drop(k: U256) => []
        view order() -> U256 => [ return(digits(m_data)) ]
        view values() -> U256 => [ return(m_data.values().fold(0, |a, v| a * 10 + v)) ]
    }
    m_data: HashMap<U256, U256> { in put(k, v) => m_data.insert(k, v) in drop(k) => m_data.remove(k) }
}
test "right_insert" for Probe { call put(1, 4) call put(2, 5) call put(3, 6) call order() expect return 123 }
test "right_update" for Probe { call put(1, 4) call put(2, 5) call put(1, 9) call values() expect return 95 }
test "right_remove" for Probe { call put(1, 4) call put(2, 5) call put(3, 6) call put(4, 7) call drop(2) call order() expect return 143 }
test "right_absent" for Probe { call put(1, 4) call put(2, 5) call drop(8) call order() expect return 12 }
test "right_again" for Probe { call put(1, 4) call put(2, 5) call put(3, 6) call drop(1) call put(1, 8) call order() expect return 321 }
test "wrong_newest_first" for Probe { call put(1, 4) call put(2, 5) call put(3, 6) call order() expect return 321 }
test "wrong_shift" for Probe { call put(1, 4) call put(2, 5) call put(3, 6) call put(4, 7) call drop(2) call order() expect return 134 }
"#;

/// Lean's maps keep their keys in the order of the EVM's key list. A write put
/// the key first, so a fold in a `pure fn` ran the other way round.
#[test]
fn a_map_keeps_its_keys_in_evm_order() {
    if let Some(log) = forge("map-order", MAP_ORDER) {
        assert_verdicts(&log, 5, 2);
    }
    let project = generate("map-order-lean", MAP_ORDER, LEAN);
    assert_statements_decided(&project, &["right_insert", "right_update", "right_remove", "right_absent", "right_again"], "Routes.order");
}

/// `form` is the invariant's subject; `n` its member as a check reads it.
fn action_outcomes(form: &str, action: &str, n: &str, trace: bool) -> String {
    let mut src = String::from(
        r#"
entity Dial {
    routes {
        #[factory_only] constructor() => []
        tick(v: U256) => []
        halt() where m_n > 1000 : throw 8 => []
    }
    m_n: U256 { in tick(v) => m_n + 1 }
}
"#,
    );
    let mut inv = |name: &str, body: &str, checks: &str| {
        src.push_str(&format!(
            "invariant \"{name}\" for {form} {{\n    ctx {{ sys::now: 100 }}\n    action {action}{body}\n    check {checks}\n}}\n"
        ));
    };
    // The time a body moved stays when its call reverts, or it skips.
    inv("wrong time after a revert", "halt() { advanceTime(10) }", "sys::now == 100");
    inv("wrong time after a skip", "halt() { advanceTime(10) skip if true }", "sys::now == 100");
    inv("right no time past a skip", "halt() { skip if true advanceTime(10) }", "sys::now == 100");
    // A `skip if` that never holds changes nothing below it.
    inv("wrong bound after the time", "tick(v: U256) { skip if false advanceTime(10) bound v in 0..sys::now }", &format!("{n} == 0"));
    inv("wrong assume after the time", "tick(v: U256) { bound v in 0..3 advanceTime(10) assume sys::now > 100 }", &format!("{n} == 0"));
    if trace {
        for (outcome, body) in [("a skip", "halt() { skip if true }"), ("a revert", "halt() { }")] {
            inv(&format!("wrong length of {outcome}"), body, "trace::length == 0");
            inv(&format!("right count of {outcome}"), body, "trace::count(halt) == 0");
            inv(&format!("right last of {outcome}"), body, "!trace::lastWas(halt)");
        }
    }
    src
}

/// An action's body runs once, from the top, and ends rejected, skipped,
/// reverted or run. `trace::length` counts every step taken, `trace::count` and
/// `trace::lastWas` only calls that succeeded.
#[test]
fn an_action_body_runs_in_order_and_counts_its_outcome() {
    let single = action_outcomes("Dial", "", "m_n", true);
    let multi = action_outcomes("{ d: Dial }", "d.", "d.m_n", false);
    for (stem, src, passed, failed) in [("outcomes", &single, 5, 6), ("outcomes-multi", &multi, 1, 4)] {
        if let Some(log) = forge(stem, src) {
            assert_verdicts(&log, passed, failed);
        }
    }

    let project = generate("outcomes-lean", &single, LEAN);
    let world = "def w : Cambrian.Generated.World := { Cambrian.Generated.World.withDial Cambrian.Generated.World.default {} Dial.State.default with block := { Cambrian.BlockEnv.default with timestamp := 100#256 } }\n\
                 def now (r : Cambrian.RouteResult Cambrian.Generated.World) := match r with | .ok w => (w.block.timestamp).toNat | .error _ => 0\n\
                 def c := Cambrian.MsgCtx.default\n";
    let mut script = format!("import Cambrian.Generated.DialSpec\nnamespace Dial.Spec.Invariants\n{world}");
    for (slug, fact) in [
        ("wrong_time_after_a_revert", "now (runTrace w {} c [.halt, .halt]) = 120"),
        ("wrong_time_after_a_skip", "now (runTrace w {} c [.halt]) = 110"),
        ("right_no_time_past_a_skip", "now (runTrace w {} c [.halt]) = 100"),
        // In range at the moved time, out of range before it; then just past the range.
        ("wrong_bound_after_the_time", "traceValid w {} c [.tick 109#256] = true ∧ traceValid w {} c [.tick 110#256] = false"),
        ("wrong_assume_after_the_time", "traceValid w {} c [.tick 1#256] = true"),
        ("wrong_length_of_a_skip", "(finalAcc w {} c accInit [.halt, .halt]).len = 2"),
        ("right_count_of_a_skip", "(finalAcc w {} c accInit [.halt]).count_halt = 0"),
        ("right_last_of_a_skip", "((finalAcc w {} c accInit [.halt]).last == LastAction.halt) = false"),
        ("wrong_length_of_a_revert", "(finalAcc w {} c accInit [.halt, .halt]).len = 2"),
        ("right_count_of_a_revert", "(finalAcc w {} c accInit [.halt]).count_halt = 0"),
        ("right_last_of_a_revert", "((finalAcc w {} c accInit [.halt]).last == LastAction.halt) = false"),
    ] {
        script.push_str(&format!("section\nopen {slug}\nexample : {fact} := by decide +kernel\nend\n"));
    }
    script.push_str("end Dial.Spec.Invariants\n");
    lean_accepts(&project, &script);

    let project = generate("outcomes-multi-lean", &multi, LEAN);
    let mut script = format!("import Cambrian.Generated.DialSpec\nnamespace Dial.Spec.Invariants\n{world}");
    for (slug, fact) in [
        ("wrong_time_after_a_revert", "now (runTrace w c {} [.d_halt, .d_halt]) = 120"),
        ("wrong_time_after_a_skip", "now (runTrace w c {} [.d_halt]) = 110"),
        ("right_no_time_past_a_skip", "now (runTrace w c {} [.d_halt]) = 100"),
        ("wrong_bound_after_the_time", "traceValid w c {} [.d_tick 109#256] = true ∧ traceValid w c {} [.d_tick 110#256] = false"),
        ("wrong_assume_after_the_time", "traceValid w c {} [.d_tick 1#256] = true"),
    ] {
        script.push_str(&format!("section\nopen {slug}\nexample : {fact} := by decide +kernel\nend\n"));
    }
    script.push_str("end Dial.Spec.Invariants\n");
    lean_accepts(&project, &script);
}
