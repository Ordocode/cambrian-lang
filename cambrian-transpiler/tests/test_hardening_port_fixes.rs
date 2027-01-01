// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! Forms the `cambrian-hardening` port lifted, observed end to end:
//! `tests/fixtures/hardening_port/<name>/` projects run their own `test`
//! blocks under Forge (and build under Lean), and hardening's hand-written
//! oracles run against land's output of their fixtures.

#[path = "harness/fixture_exec.rs"]
mod fixture_exec;

use std::path::Path;

fn forge_fixture(name: &str) {
    let fixture = format!("hardening_port/{name}");
    if !fixture_exec::require_forge(&fixture) {
        return;
    }
    let dir = fixture_exec::scratch_copy(&fixture, "forge");
    fixture_exec::transpile(&dir, "project.yaml");
    let build = dir.join("build");
    fixture_exec::prepare_forge(&build, &fixture, &[]);
    fixture_exec::assert_forge_passes(&build, &["-vv"]);
}

fn lean_fixture(name: &str, yaml: &str, out: &str) {
    let fixture = format!("hardening_port/{name}");
    if !fixture_exec::require_lake(&fixture) {
        return;
    }
    let dir = fixture_exec::scratch_copy(&fixture, "lake");
    fixture_exec::transpile(&dir, yaml);
    fixture_exec::assert_lake_builds(&dir.join(out));
}

/// Hardening's oracle `probe` (in `tests/fixtures/<fixture>`) against land's
/// output of `source` (relative to the same directory) under project `name`,
/// the name the oracle imports (`../src/_<name>_project.sol`).
fn oracle(fixture: &str, source: &str, name: &str, probe: &str) {
    if !fixture_exec::require_forge(probe) {
        return;
    }
    let root = std::env::temp_dir().join(format!(
        "cambrian-hardening-oracle-{name}-{}-{}",
        probe.replace('.', "-"),
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&root);
    std::fs::create_dir_all(&root).expect("mkdir oracle scratch");
    let file = Path::new(source).file_name().unwrap().to_str().unwrap();
    std::fs::copy(fixture_exec::fixture_dir(fixture).join(source), root.join(file)).expect("copy source");
    std::fs::write(
        root.join("project.yaml"),
        format!("name: {name}\ntarget: evm\ndeterministic_addresses: true\nsources: [{file}]\noutput_dir: build/\n"),
    )
    .expect("write project.yaml");
    fixture_exec::transpile(&root, "project.yaml");
    let build = root.join("build");
    fixture_exec::prepare_forge(&build, fixture, &[probe]);
    fixture_exec::assert_forge_passes(&build, &["--match-path", &format!("test/{probe}"), "-vv"]);
}

#[test]
fn forms_forge() {
    forge_fixture("forms");
}

#[test]
fn forms_lake_build() {
    lean_fixture("forms", "project.lean.yaml", "build-lean");
}

/// Group E: map pins in fuzz instances and invariant `init`, constant
/// constructor members pinned in an invariant, a subject redeployed at the
/// identity of its `deploy`, a funded first deploy kept out of `setUp`.
#[test]
fn harness_pins_forge() {
    forge_fixture("harness_pins");
}

/// Solidity printer and harness defects from hardening's tests: forall `bool`
/// and enum samples, escaped handler names, peer records in interfaces and
/// captures, `.len` through a record field, `Option` carriers in macros.
#[test]
fn printer_defects_forge() {
    forge_fixture("printer_defects");
}

/// Foundry harness and route defects from hardening's tests: a fuzz `bound`
/// after the pins it reads, a `String`-keyed map pin, a `Vec<u64>` return
/// lens, `address_of` over `^m`, a lazy `from A | B(..)`.
#[test]
fn evm_harness_forge() {
    forge_fixture("evm_harness");
}

#[test]
fn collections_forge() {
    forge_fixture("collections");
}

#[test]
fn collections_lake_build() {
    lean_fixture("collections", "project.lean.yaml", "build-lean");
}

#[test]
fn discards_forge() {
    forge_fixture("discards");
}

#[test]
fn discards_lake_build() {
    lean_fixture("discards", "project.lean.yaml", "build-lean");
}

/// An invariant iterating a member map the entity itself never iterates: the
/// map keeps a key list in the Lean state, which the check folds over
/// (single- and two-instance invariants).
#[test]
fn lean_invariant_keys_lake_build() {
    lean_fixture("lean_invariant_keys", "project.lean.yaml", "build-lean");
}

/// `^member` naming a later-declared member (LANGUAGE.md, Temporal
/// References): the Lean transform definitions are emitted callee first, so
/// the project builds; its tests are proved by `decide` and pass under Forge.
/// Found on hardening_adapted savings-circle (`m_state` reads
/// `^m_funded_count` in `deposit`'s `lock` phase).
#[test]
fn lean_temporal_order() {
    let fixture = "hardening_port/lean_temporal_order";
    if fixture_exec::require_lake(fixture) {
        let dir = fixture_exec::scratch_copy(fixture, "lake");
        fixture_exec::transpile(&dir, "project.nat.yaml");
        let lean = dir.join("build-nat");
        fixture_exec::assert_lake_builds(&lean);
        fixture_exec::assert_spec_decides(&lean, "Cambrian/Generated/ForwardSpec.lean");
    }
    forge_fixture("lean_temporal_order");
}

#[test]
fn lean_transforms_lake_build() {
    lean_fixture("lean_transforms", "project.lean.yaml", "build-lean");
    lean_fixture("lean_transforms", "project.nat.yaml", "build-lean-nat");
}

#[test]
fn oracle_map_discard() {
    oracle("native-map-discard", "source.cam", "map-discard", "Observer.t.sol");
}

#[test]
fn oracle_public_instance_send() {
    oracle("", "public-instance-send.cam", "self_target", "public-instance-send.t.sol");
}

#[test]
fn oracle_private_instance_send() {
    oracle("", "private-instance-send.cam", "self_target", "private-instance-send.t.sol");
}

#[test]
fn oracle_named_message_symbols() {
    oracle("", "named-message-symbols.cam", "self_target", "named-message-symbols.t.sol");
}

#[test]
fn oracle_typed_index_effects() {
    if !fixture_exec::fixture_dir("typed_index_effects").exists() {
        eprintln!("skipping typed_index_effects: the fixture is private (public snapshot)");
        return;
    }
    oracle("typed_index_effects", "Index.cam", "typed-index-effects", "IndexFailureTransitions.t.sol");
}

/// Group F (EVM admission): the valid forms beside the refusals below.
#[test]
fn evm_admission_forge() {
    forge_fixture("evm_admission");
}

/// Every error the CLI reports for `source` on EVM before emission: universal
/// validation, the EVM target rules and the EVM name checks.
fn evm_errors(source: &str) -> Vec<(String, String)> {
    use cambrian_transpiler::{target::Target, validate};
    let mut program = cambrian_transpiler::ProgramParser::new().parse(source).expect("parses");
    cambrian_transpiler::ast::normalize_program_types(&mut program);
    cambrian_transpiler::using_rewrite::apply_using_rewrites(&mut program);
    let mut diags = validate::validate(&program);
    diags.extend(validate::check_target_compat(&program, Target::Evm, true));
    diags.extend(validate::validate_evm_names(None, &program, Target::Evm));
    diags
        .into_iter()
        .filter(|d| d.severity == validate::Severity::Error)
        .map(|d| (d.code.to_string(), d.message))
        .collect()
}

/// Group F (EVM admission): forms that passed validation and then crashed the
/// printer or produced Solidity that does not compile, each refused with the
/// code the spec names; and the valid neighbours of the refusals.
#[test]
fn evm_admission_refusals() {
    let counter = "entity Counter { routes { #[factory_only] constructor() => [] read() -> U256 => [ return(17) ] \
                   pair() -> (u64, bool) => [ return((1, true)) ] } event Ping(value: u64); }";
    let probe = "entity Probe { routes { #[factory_only] constructor() => [] read(value: u64) -> u64 => [ return(value) ] \
                 flag() -> bool => [ return(true) ] } m_value: u64 {} }";
    let peers = "extern entity Peer { route echo() -> U256; } extern entity Other { route flag() -> bool; }";
    let token = "entity Token { routes { #[factory_only] constructor() => [] totalSupply() -> U256 => [return(m_supply)] } \
                 m_supply: U256 { in constructor() => 0 MUT } } \
                 invariant \"selected\" for Token { action constructor() {} track { let s = totalSupply(); } check s == totalSupply() }";
    let refused: Vec<(String, &str, &str)> = vec![
        // The implicit `result` exists only inside `expect <bool>` (T38).
        (format!("{counter} property \"p\" () for Counter {{ call read() expect panic result }}"), "T38", "only available"),
        // `expect emit` of an unknown event, or with the wrong arity (V34 / V35).
        (format!("{counter} test \"t\" for Counter {{ expect emit Missing(7) call read() }}"), "V34", "Missing"),
        (format!("{counter} test \"t\" for Counter {{ expect emit Ping(7, 1) call read() }}"), "V35", "Ping"),
        // A tuple expectation of another arity than the result (Y01).
        (format!("{counter} test \"t\" for Counter {{ call pair() expect return (1, true, false) }}"), "Y01", "3 values"),
        // Typed literal arithmetic in a constant (Y01 / E31, as the untyped forms).
        ("library Values { const BAD: u8 = (255 as u8) + (1 as u8) } entity E { m_x: u8 {} }".into(), "Y01", "overflows"),
        ("library Values { const BAD: u8 = (1 as u8) / (0 as u8) } entity E { m_x: u8 {} }".into(), "E31", "division by zero"),
        ("library Values { const BAD: u8 = (1 as u8) % (0 as u8) } entity E { m_x: u8 {} }".into(), "E31", "remainder by zero"),
        ("library Values { const BAD: u8 = (1 as u8) - (2 as u8) } entity E { m_x: u8 {} }".into(), "Y01", "overflows"),
        // An invariant check calling a state-changing route (I17).
        (token.replace("MUT", "in totalSupply() => m_supply + 1"), "I17", "changes state"),
        // Typed receivers follow the lexical scope; a disjunction refines the
        // sender only if both arms do (V23).
        (format!("{peers} entity Host {{ identity p: Address<Peer> routes {{ run(p: address) => [ var a = echo() ~> p; ] }} }}"), "V23", "untyped"),
        (format!("{peers} entity Host {{ identity p: Address<Peer> routes {{ run(raw: address) => [ let p = raw; var a = echo() ~> p; ] }} }}"), "V23", "untyped"),
        ("entity Peer { routes { echo() => [] } } entity Host { routes { run() where msg::sender == Peer.address() || true : throw 1 => [ echo() ~> msg::sender ] } }".into(), "V23", "untyped"),
        // `none` of an `Option` whose payload is a record (X01).
        ("record Item { n: u8 } entity NoneProbe { routes { view item() -> Option<Item> => [ return(none) ] } m_x: u64 {} }".into(), "X01", "`none` of an `Option`"),
        // A program alias whose target an entity or library declares again (X01).
        ("record Row { n: u8 } type GlobalRow = Row entity Probe { type Row = u64 routes { view get() -> u8 => [ return(m_row.n) ] } m_row: GlobalRow {} }".into(), "X01", "program alias `GlobalRow`"),
        ("record Row { n: u8 } type GlobalRow = Row entity Probe { type Row = u64 routes { view echo(x: GlobalRow) -> GlobalRow => [ return(x) ] } m_dummy: u64 {} }".into(), "X01", "program alias `GlobalRow`"),
        ("record Row { n: u8 } type GlobalRow = Row entity Probe { type Row = u64 event Changed(row: GlobalRow); m_dummy: u64 {} }".into(), "X01", "program alias `GlobalRow`"),
        // A source record or enum named like an `Option` carrier the output
        // declares in its scope, or one its contract names (E33).
        ("record Row { n: u8 } record Option_Row { x: bool } record Box { value: Option<Row> } entity Probe { m_b: Box {} }".into(), "E33", "Option_Row"),
        ("record Row { n: u8 } record Global { value: Option<Row> } entity Probe { record Option_Row { enabled: bool } m_global: Global {} }".into(), "E33", "Option_Row"),
        ("record Row { n: u8 } record Global { value: Option<Row> } entity Probe { record Option_Row_Tag { enabled: bool } m_global: Global {} }".into(), "E33", "Option_Row_Tag"),
        ("entity Probe { record Row { n: u64 } record Option_Row { x: bool } record Box { value: Option<Row> } m_b: Box {} }".into(), "E33", "Option_Row"),
        // An entity's own `Option_Row` carrier where a program record it uses
        // needs the program's (X01).
        ("record Row { n: u8 } record Global { value: Option<Row> } entity Probe { record Row { n: u64 } m_own: Option<Row> {} m_global: Global {} }".into(), "X01", "Solidity cannot name both"),
        // A `for` binding hides a typed member of its name (V23 on a raw element).
        ("extern entity Peer { route ping(); } entity Host { identity p: Address<Peer> routes { run(xs: Vec<address>) => [ for p in xs => [ ping() ~> p ] ] } }".into(), "V23", "untyped address"),
        // A peer `deploy .. with` pin on a member that is not one storage word (X01).
        ("record Rec { n: u64 } pure fn five() -> Rec { Rec { n: 5 } } entity Owner { routes { #[factory_only] constructor() => [] view ping() -> u64 => [ return(value.n) ] } value: Rec {} } entity Host { routes { #[factory_only] constructor() => [] } m_x: u64 {} } test \"pin\" for Host { deploy peer = Owner() with { value: five() } call peer.ping() expect return 5 }".into(), "X01", "not one storage word"),
    ];
    for (source, code, fragment) in &refused {
        let errors = evm_errors(source);
        assert!(
            errors.iter().any(|(c, m)| c == code && m.contains(fragment)),
            "expected {code} ({fragment}) for:\n{source}\ngot: {errors:?}"
        );
    }
    let admitted: Vec<String> = vec![
        "extern entity Peer { route ping(); } entity Host { identity p: Address<Peer> routes { run(xs: Vec<Address<Peer>>) => [ for p in xs => [ ping() ~> p ] ] } }".into(),
        format!("{probe} test \"t\" for Probe {{ let result: u64 = 7 call flag() call read(result) expect return 7 }}"),
        format!("{counter} test \"t\" for Counter {{ call pair() expect return (1, true) }}"),
        "library Values { const SAFE: u8 = (254 as u8) + (1 as u8) } entity E { m_x: u8 {} }".into(),
        token.replace("MUT", ""),
        format!("{peers} entity Host {{ identity p: Address<Other> routes {{ run(p: Address<Peer>) -> U256 => [ var answer = echo() ~> p; return(answer) ] }} }}"),
        "entity Peer { routes { echo() => [] } } entity Host { routes { run() where msg::sender == Peer.address() || msg::sender == Peer.address() : throw 1 => [ echo() ~> msg::sender ] } }".into(),
        "record Row { n: u8 } type GlobalRow = Row entity Probe { type Unrelated = u64 m_row: GlobalRow {} }".into(),
        "record Row { n: u8 } record Box { value: Option<Row> } type Option_Row = u64 entity Probe { m_b: Box {} }".into(),
        "record Row { n: u8 } record Global { value: Option<Row> } entity Probe { m_global: Global {} } entity Other { record Option_Row { enabled: bool } m_dummy: u64 {} }".into(),
        "record Row { n: u8 } entity Probe { record Row { n: u64 } record Wrapper { item: Option<Row> } m_w: Wrapper {} }".into(),
    ];
    for source in &admitted {
        let errors = evm_errors(source);
        assert!(errors.is_empty(), "refused a valid program:\n{source}\n{errors:?}");
    }
}

/// Lean default-profile semantics defects found by hardening's tests: each
/// project builds, and its proofs file checks the generated model's values
/// with `decide` (no `sorry`).
fn lean_semantics(yaml: &str, out: &str, proofs: Option<&str>) {
    let fixture = "hardening_port/lean_semantics";
    if !fixture_exec::require_lake(fixture) {
        return;
    }
    let dir = fixture_exec::scratch_copy(fixture, "lake");
    fixture_exec::transpile(&dir, yaml);
    let lean = dir.join(out);
    fixture_exec::assert_lake_builds(&lean);
    if let Some(proofs) = proofs {
        fixture_exec::assert_proofs_check(&lean, &dir.join(proofs));
    }
}

/// `std::str::parse_u*` reads digits most significant first.
#[test]
fn lean_parse_radix_digit_order() {
    lean_semantics("project.parse.nat.yaml", "build-parse-nat", Some("ProofsParse.lean"));
    lean_semantics("project.parse.bitvec.yaml", "build-parse-bitvec", Some("ProofsParse.lean"));
}

/// A phase capture from an extern route takes that route's return type.
#[test]
fn lean_phase_capture_types() {
    lean_semantics("project.captures.nat.yaml", "build-captures-nat", None);
    lean_semantics("project.captures.bitvec.yaml", "build-captures-bitvec", None);
}

/// Program-scope aliases and types are not captured by an entity's local
/// declarations of the same name.
#[test]
fn lean_program_scope_types_ignore_entity_locals() {
    lean_semantics("project.domains.yaml", "build-domains", None);
}

/// An invariant `check` querying a route that can fail requires the query to succeed.
#[test]
fn lean_invariant_fallible_query() {
    lean_semantics("project.query.yaml", "build-query", Some("ProofsQuery.lean"));
}

/// `^m` in a transform that ignores or shadows the route's arguments.
#[test]
fn lean_temporal_forwarding() {
    lean_semantics("project.temporal.yaml", "build-temporal", Some("ProofsTemporal.lean"));
}

/// A spec `deploy` runs an argument-free constructor too.
#[test]
fn lean_deploy_runs_argument_free_constructor() {
    lean_semantics("project.deploy.yaml", "build-deploy", Some("ProofsDeploy.lean"));
}

/// A deploy expected to throw does not retarget later subject calls.
#[test]
fn lean_reverted_deploy_keeps_subject() {
    lean_semantics("project.body_owned.yaml", "build-body-owned", Some("ProofsBodyOwned.lean"));
}

/// A private route sent to another instance of its entity has a call-log kind.
#[test]
fn lean_private_instance_send() {
    lean_semantics("project.private_send.yaml", "build-private-send", Some("ProofsPrivateSend.lean"));
}

/// Lean name hygiene: keyword-named fields / parameters / lets, enum variants
/// differing by case or named like Lean companions, program-scope types named
/// like Lean root declarations, action parameters and `track` bindings named
/// like the generated specification binders, multi-instance actions spelling
/// alike, and entities whose modules or storage fields collide. Each project
/// builds; `Checks.lean` observes the values on the `nat` model.
#[test]
fn lean_names_lake_build() {
    let fixture = "hardening_port/lean_names";
    lean_fixture("lean_names", "project.overflow-panic.yaml", "build-lean-overflow-panic");
    lean_fixture("lean_names", "project.storage.yaml", "build-lean-storage");
    if !fixture_exec::require_lake(fixture) {
        return;
    }
    let dir = fixture_exec::scratch_copy(fixture, "lake-checks");
    fixture_exec::transpile(&dir, "project.nat.yaml");
    let out = dir.join("build-lean-nat");
    fixture_exec::assert_lake_builds(&out);
    std::fs::copy(dir.join("Checks.lean"), out.join("Checks.lean")).expect("copy Checks.lean");
    let checks = std::process::Command::new("lake")
        .args(["env", "lean", "Checks.lean"])
        .current_dir(&out)
        .output()
        .expect("run lake env lean");
    assert!(
        checks.status.success(),
        "Checks.lean failed in {}:\n{}\n{}",
        out.display(),
        String::from_utf8_lossy(&checks.stdout),
        String::from_utf8_lossy(&checks.stderr)
    );
}

/// Land audit of `fbdb0b1d` and its Lean gold-vesting follow-up
/// (`tests/fixtures/hardening_port/land_audit*`): transpile `yaml` and pin the
/// generated `spec` text; with lake, build and check `proofs`.
fn land_audit_lean(yaml: &str, out: &str, spec: &str, pins: &[&str], proofs: Option<&str>) {
    let fixture = "hardening_port/land_audit";
    let dir = fixture_exec::scratch_copy(fixture, "audit");
    fixture_exec::transpile(&dir, yaml);
    let lean = dir.join(out);
    let text = std::fs::read_to_string(lean.join("Cambrian/Generated").join(spec)).expect("read generated spec");
    for pin in pins {
        assert!(text.contains(pin), "{spec} lacks `{pin}`:\n{text}");
    }
    if !fixture_exec::require_lake(fixture) {
        return;
    }
    fixture_exec::assert_lake_builds(&lean);
    if let Some(proofs) = proofs {
        fixture_exec::assert_proofs_check(&lean, &dir.join(proofs));
    }
}

/// A (land audit): the checks flushed before a final expected throw are part
/// of the goal. C: after a successful `deploy` of the subject entity,
/// `expect state` reads that instance, as the Foundry harness does.
#[test]
fn land_audit_spec_expectations() {
    land_audit_lean(
        "project.expectations.yaml",
        "build-expectations",
        "CounterSpec.lean",
        &["__e0 ∧ thrown_0 = Cambrian.ThrowCode.ofNat 71"],
        Some("ProofsExpectations.lean"),
    );
    land_audit_lean(
        "project.expectations.yaml",
        "build-expectations",
        "GaugeSpec.lean",
        &["let inst := a_inst", "let inst := b_inst"],
        None,
    );
}

/// Lean gold-vesting regressions: an empty storage-map pin, a private
/// self-message, an identity pinned by `with { * }`, and call arguments
/// evaluated in the spec subject's context. Each used to panic or fail lake.
#[test]
fn land_audit_gold_vesting() {
    land_audit_lean("project.seeds.yaml", "build-seeds", "SeedsSpec.lean", &["m_balances := Cambrian.AddressMap.empty"], None);
    land_audit_lean("project.self_message.yaml", "build-self_message", "SelfMessageRoutes.lean", &["Call.SelfMessage_unlockGuard"], None);
    land_audit_lean("project.identity_pin.yaml", "build-identity_pin", "IdentifiedSpec.lean", &["m_owner := m_owner"], None);
    land_audit_lean(
        "project.peer.yaml",
        "build-peer",
        "CallerSpec.lean",
        &["Peer.Routes.echo w p_inst ctx (Caller.address inst)"],
        None,
    );
}

/// D / E (land audit): `skip if` in a multi-entity invariant action and
/// `advanceTime` inside any action body reach the Foundry handler.
#[test]
fn land_audit_actions_forge() {
    forge_fixture("land_audit_actions");
}

/// B (land audit, owner ruling): an `expect emit` matches only the events of
/// the call it precedes, several in a row as an ordered subsequence, and none
/// of a reverted call. Its arguments are evaluated where it is written, before
/// the call, as Foundry evaluates the `emit` after `vm.expectEmit`.
#[test]
fn land_audit_expect_emit_scope() {
    land_audit_lean(
        "project.emits.yaml",
        "build-emits",
        "SignalSpec.lean",
        &[
            "let events_0 := w.events.length",
            "let __ev1 := (Cambrian.Generated.Event.Mark 8)",
            "List.Sublist [__ev0, __ev1] (w.events.drop",
            // Evaluated before the call, in the pre-call world.
            "let __ev0 := (Cambrian.Generated.Event.Mark (Cambrian.Generated.World.signal w inst).m_value)\n  let events_0 := w.events.length\n  let w := Signal.Routes.stamp w inst ctx 7",
        ],
        Some("ProofsEmits.lean"),
    );
}

/// E (land audit, owner ruling): `advanceTime(secs)` in an action body and the
/// `#[with_time]` action move the Lean block's timestamp and number, as
/// Foundry's `vm.warp` + `vm.roll` do.
#[test]
fn land_audit_lean_advance_time() {
    let pin = "{ w with block := { w.block with number := w.block.number + 1 } }";
    land_audit_lean("project.time.nat.yaml", "build-time-nat", "ClockSpec.lean", &[pin], Some("ProofsTime.lean"));
    land_audit_lean("project.time.overflow-panic.yaml", "build-time-overflow-panic", "ClockSpec.lean", &[pin], None);
}

/// H (land audit, owner ruling): generated tests compile without via-IR and
/// the optimizer: each call step is its own Solidity block.
#[test]
fn land_audit_step_scopes_forge() {
    forge_fixture("land_audit_scopes");
}

/// D (land audit, owner ruling): a multi-entity invariant's Lean step honours
/// `skip if` and state-dependent `bound`s, and `assume` restricts its traces.
#[test]
fn land_audit_multi_invariant_actions() {
    land_audit_lean(
        "project.invariants.nat.yaml",
        "build-invariants-nat",
        "LeftBoxSpec.lean",
        &["if !((v > 0)) then", "traceValid w ctx inst_a inst_b trace = true →"],
        Some("ProofsInvariants.lean"),
    );
    land_audit_lean("project.invariants.overflow-panic.yaml", "build-invariants-overflow-panic", "CapSpec.lean", &["def traceValid"], None);
}

/// I (land audit, owner rulings): `evm::codeSize` on Lean. Live program
/// instances have positive, otherwise unknown code; other addresses read the
/// environment (0 in the fresh world); an inline constructor sees no code at
/// its own address, the factory initializer does.
#[test]
fn land_audit_lean_code_size() {
    land_audit_lean(
        "project.code.yaml",
        "build-code",
        "World.lean",
        &["foreign_code := fun _ => 0#256", "opaque World.runtimeCodeToken : {n : Cambrian.U256 // 0 < n}"],
        Some("ProofsCode.lean"),
    );
    // Without deterministic deploys `Split`'s constructor runs inline too.
    land_audit_lean(
        "project.code.inline.yaml",
        "build-code-inline",
        "SplitRoutes.lean",
        &["(if (Split.address inst) = Split.address inst then 0#256 else"],
        None,
    );
}

/// Value sent to an entry point that takes none (`platform::NonPayableValue`):
/// `NativeValue.cam` holds on both targets, and `WrongNativeValue.cam`, which
/// claims the calls succeed, on neither.
#[test]
fn native_value_forge() {
    let fixture = "hardening_port/native_value";
    if !fixture_exec::require_forge(fixture) {
        return;
    }
    forge_fixture("native_value");
    let dir = fixture_exec::scratch_copy(fixture, "wrong");
    fixture_exec::transpile(&dir, "project.wrong.yaml");
    let build = dir.join("build-wrong");
    fixture_exec::prepare_forge(&build, fixture, &[]);
    fixture_exec::assert_forge_fails_with(&build, &["-vv"], "0 passed; 6 failed");
}

#[test]
fn native_value_lean() {
    let fixture = "hardening_port/native_value";
    if !fixture_exec::require_lake(fixture) {
        return;
    }
    let dir = fixture_exec::scratch_copy(fixture, "lake");
    for numerics in ["nat", "overflow-panic"] {
        for (yaml, out, proofs) in [
            ("project.lean", "build", "ProofsNativeValue.lean"),
            ("project.wrong.lean", "build-wrong", "ProofsWrong.lean"),
        ] {
            fixture_exec::transpile(&dir, &format!("{yaml}.{numerics}.yaml"));
            let lean = dir.join(format!("{out}-{numerics}"));
            fixture_exec::assert_lake_builds(&lean);
            fixture_exec::assert_proofs_check(&lean, &dir.join(proofs));
        }
    }
}

/// The emitted form of the same model, checked without `lake`: a call is
/// guarded exactly when it may carry value into a route that takes none.
#[test]
fn native_value_lean_guards() {
    let dir = fixture_exec::scratch_copy("hardening_port/native_value", "text");
    fixture_exec::transpile(&dir, "project.lean.nat.yaml");
    let generated = dir.join("build-nat/Cambrian/Generated");
    let read = |file: &str| std::fs::read_to_string(generated.join(file)).expect(file);
    let spec = read("SeatsSpec.lean");
    let theorem = |name: &str| {
        let body = spec.split(&format!("theorem {name} :")).nth(1).expect(name);
        body.split("\ntheorem ").next().unwrap().to_string()
    };
    let guard = |ctx: &str, call: &str| {
        format!("(if {ctx}.value = 0#256 then {call} else Except.error (Cambrian.ThrowCode.ofNat 90005)")
    };
    assert!(theorem("value_is_rejected").contains(&guard("ctx_call", "Seats.Routes.book w inst ctx_call")));
    assert!(theorem("a_route_that_cannot_fail_rejects_value")
        .contains(&guard("ctx_call", "Except.ok (Seats.Routes.bump w inst ctx_call)")));
    assert!(theorem("a_pinned_value_is_rejected").contains(&guard("ctx", "Seats.Routes.book w inst ctx")));
    for unguarded in [
        "the_guard_answers_without_value",
        "zero_is_an_ordinary_call",
        "value_reaches_one_call",
        "a_deploy_takes_the_value",
        "an_internal_call_keeps_the_message",
    ] {
        assert!(!theorem(unguarded).contains("90005"), "{unguarded}");
    }
    let sender = read("SenderRoutes.lean");
    let route = |name: &str| sender.split(&format!("def {name} ")).nth(1).expect(name).split("\ndef ").next().unwrap().to_string();
    assert!(route("poke").contains("if !((BitVec.ofNat 256 v) = 0#256) then throw (Cambrian.ThrowCode.ofNat 90005)"));
    assert!(!route("pokeZero").contains("90005"));
    assert!(route("pokeAt").contains("(if (BitVec.ofNat 256 v) = 0#256 then"));
}

/// A `ctx { msg::value }` pin is the first call's value in a property, and in
/// an invariant the value of every action whose route accepts one
/// (`ValuePins.cam`, `SystemPins.cam`); the claims of `WrongValuePins.cam` hold
/// on neither target.
#[test]
fn value_pins_forge() {
    let fixture = "hardening_port/value_pins";
    if !fixture_exec::require_forge(fixture) {
        return;
    }
    forge_fixture("value_pins");
    let dir = fixture_exec::scratch_copy(fixture, "system-wrong");
    for (yaml, out) in [("project.system.yaml", "build-system"), ("project.wrong.yaml", "build-wrong")] {
        fixture_exec::transpile(&dir, yaml);
        fixture_exec::prepare_forge(&dir.join(out), fixture, &[]);
    }
    fixture_exec::assert_forge_passes(&dir.join("build-system"), &["-vv"]);
    fixture_exec::assert_forge_fails_with(&dir.join("build-wrong"), &["-vv"], "0 tests passed, 5 failed");
}

#[test]
fn value_pins_lean() {
    let fixture = "hardening_port/value_pins";
    if !fixture_exec::require_lake(fixture) {
        return;
    }
    let dir = fixture_exec::scratch_copy(fixture, "lake");
    for (yaml, out, proofs) in [
        ("project.lean.nat.yaml", "build-nat", "ProofsValuePins.lean"),
        ("project.system.lean.nat.yaml", "build-system-nat", "ProofsSystemPins.lean"),
        ("project.wrong.lean.nat.yaml", "build-wrong-nat", "ProofsWrong.lean"),
        ("project.wrong.lean.overflow-panic.yaml", "build-wrong-overflow-panic", "ProofsWrong.lean"),
    ] {
        fixture_exec::transpile(&dir, yaml);
        let lean = dir.join(out);
        fixture_exec::assert_lake_builds(&lean);
        fixture_exec::assert_proofs_check(&lean, &dir.join(proofs));
    }
}

/// The emitted form of the same rule, checked without `lake` or `forge`.
#[test]
fn value_pins_emission() {
    let dir = fixture_exec::scratch_copy("hardening_port/value_pins", "text");
    fixture_exec::transpile(&dir, "project.lean.nat.yaml");
    let spec = std::fs::read_to_string(dir.join("build-nat/Cambrian/Generated/VaultSpec.lean")).expect("spec");
    let reset = "let ctx := { ctx with value := 0#256 }";
    let after = |text: &str, from: &str| text.split(from).nth(1).unwrap_or_else(|| panic!("{from}\n{text}")).to_string();
    let twice = after(&spec, "theorem the_pin_reaches_the_first_call_only :");
    let twice = twice.split(":= by").next().unwrap();
    let calls: Vec<&str> = twice.split("Vault.Routes.pay w inst ctx").collect();
    assert_eq!(calls.len(), 3, "{twice}");
    assert!(!calls[0].contains(reset) && calls[1].contains(reset) && !calls[2].contains(reset), "{twice}");
    let step = after(&spec, "def step ");
    let step = step.split("\ndef ").next().unwrap();
    let (pay, poke) = step.split_once("| .poke").expect("the poke arm");
    assert!(!pay.contains(reset) && poke.contains(reset), "{step}");

    fixture_exec::transpile(&dir, "project.yaml");
    let test = |file: &str| std::fs::read_to_string(dir.join("build/test").join(file)).expect(file);
    let handler = test("Invariant_Vault_payable_actions_send_the_pin.t.sol");
    assert!(handler.contains("_vault.pay{value: __cam_msg_value}()"), "{handler}");
    assert!(handler.contains("_vault.poke()"), "{handler}");
    assert!(handler.contains("_handler.cam_wire(_vault, 3);"), "{handler}");
    // The precondition reads the value the first call sends.
    let fuzz = test("Vault.t.sol");
    assert!(fuzz.contains("vm.assume((msg_value > 5));"), "{fuzz}");
}

/// The first call spends the pin, so a later call to a route that cannot fail
/// has nothing to reject (L5).
#[test]
fn a_spent_value_pin_rejects_nothing() {
    let dir = fixture_exec::scratch_copy("hardening_port/value_pins", "spent");
    let file = dir.join("ValuePins.cam");
    let source = std::fs::read_to_string(&file).expect("source");
    std::fs::write(
        &file,
        format!(
            "{source}\nproperty \"spent\" for Vault ctx {{ msg::value: 7 }} {{\n    call pay()\n    call poke()\n    expect throw platform::NonPayableValue\n}}\n"
        ),
    )
    .expect("write source");
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_cambrian-transpiler"))
        .arg("--project")
        .arg(dir.join("project.lean.nat.yaml"))
        .output()
        .expect("run transpiler");
    let log = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    assert!(!out.status.success(), "{log}");
    assert!(log.contains("[L5]: property 'spent'"), "{log}");
}

/// `msg::value` in a spec body reads the value of the last `msg { value }` step
/// until a call sends it, on both targets (`ValueReads.cam`); the claims of
/// `WrongValueReads.cam` hold on neither.
#[test]
fn value_reads_forge() {
    let fixture = "hardening_port/value_reads";
    if !fixture_exec::require_forge(fixture) {
        return;
    }
    forge_fixture("value_reads");
    let dir = fixture_exec::scratch_copy(fixture, "wrong");
    fixture_exec::transpile(&dir, "project.wrong.yaml");
    let wrong = dir.join("build-wrong");
    fixture_exec::prepare_forge(&wrong, fixture, &[]);
    fixture_exec::assert_forge_fails_with(&wrong, &["-vv"], "0 tests passed, 5 failed");
}

#[test]
fn value_reads_lean() {
    let fixture = "hardening_port/value_reads";
    if !fixture_exec::require_lake(fixture) {
        return;
    }
    let dir = fixture_exec::scratch_copy(fixture, "lake");
    for (yaml, out, proofs) in [
        ("project.lean.nat.yaml", "build-nat", "ProofsValueReads.lean"),
        ("project.wrong.lean.nat.yaml", "build-wrong-nat", "ProofsWrong.lean"),
        ("project.wrong.lean.overflow-panic.yaml", "build-wrong-overflow-panic", "ProofsWrong.lean"),
    ] {
        fixture_exec::transpile(&dir, yaml);
        let lean = dir.join(out);
        fixture_exec::assert_lake_builds(&lean);
        fixture_exec::assert_proofs_check(&lean, &dir.join(proofs));
    }
}

/// The emitted form of the same rule, checked without `lake` or `forge`.
#[test]
fn value_reads_emission() {
    let dir = fixture_exec::scratch_copy("hardening_port/value_reads", "text");
    fixture_exec::transpile(&dir, "project.lean.nat.yaml");
    let spec = std::fs::read_to_string(dir.join("build-nat/Cambrian/Generated/VaultSpec.lean")).expect("spec");
    let theorem = |name: &str| {
        let text = spec.split(&format!("theorem {name} :")).nth(1).unwrap_or_else(|| panic!("{name}\n{spec}"));
        text.split(":= by").next().unwrap().to_string()
    };
    let in_order = |text: &str, parts: &[&str]| {
        let mut rest = text;
        for part in parts {
            rest = rest.split_once(part).unwrap_or_else(|| panic!("{part}\n{text}")).1;
        }
    };
    in_order(
        &theorem("a_read_before_the_call"),
        &[
            "let ctx := { ctx with value := (5 : Cambrian.U256) }",
            "let v := (ctx.value).toNat",
            "Vault.Routes.pay w inst ctx\n",
            "let ctx := { ctx with value := 0#256 }",
            "let after := (ctx.value).toNat",
        ],
    );
    // A value nothing reads stays in the message of its call.
    let last = theorem("the_last_step_wins");
    in_order(&last, &["let ctx_call := { ctx with value := (2 : Cambrian.U256) }", "Vault.Routes.pay w inst ctx_call\n"]);

    fixture_exec::transpile(&dir, "project.yaml");
    let test = std::fs::read_to_string(dir.join("build/test/Vault.t.sol")).expect("test");
    // The value is not computed again after the call.
    in_order(
        &test,
        &[
            "uint256 __cam_value_2 = (_vault.m_total() + 1);",
            "_vault.pay{value: __cam_value_2}();",
            "assertTrue((__cam_value_2 == 4)",
        ],
    );
    assert!(test.contains("vm.assume((sent > 5));"), "{test}");
}

/// The Lean build does not fail on a guard, precondition or argument that
/// applies a `pure fn` (`PureGuards.cam`), and each claim is proved by the
/// generated ladder; the claims hold under Forge too.
#[test]
fn pure_guards_forge() {
    forge_fixture("pure_guards");
}

#[test]
fn pure_guards_lean() {
    let fixture = "hardening_port/pure_guards";
    if !fixture_exec::require_lake(fixture) {
        return;
    }
    let dir = fixture_exec::scratch_copy(fixture, "lake");
    for (yaml, out) in [("project.lean.nat.yaml", "build-nat"), ("project.lean.overflow-panic.yaml", "build-overflow-panic")] {
        fixture_exec::transpile(&dir, yaml);
        fixture_exec::assert_lake_builds(&dir.join(out));
    }
    // Without the `sorry` rung the same ladder closes every statement.
    for spec in ["OwnedSpec", "BoxSpec"] {
        let text = std::fs::read_to_string(dir.join(format!("build-nat/Cambrian/Generated/{spec}.lean"))).expect(spec);
        assert!(text.contains("    | sorry\n") && !text.contains("by sorry"), "{text}");
        let strict = dir.join(format!("Strict{spec}.lean"));
        std::fs::write(&strict, text.replace("    | sorry\n", "")).expect("write strict spec");
        fixture_exec::assert_proofs_check(&dir.join("build-nat"), &strict);
    }
}

/// The ladder names the pure fns a statement can evaluate, callees first, and
/// no others.
#[test]
fn pure_guards_emission() {
    let dir = fixture_exec::scratch_copy("hardening_port/pure_guards", "text");
    fixture_exec::transpile(&dir, "project.lean.nat.yaml");
    let spec = std::fs::read_to_string(dir.join("build-nat/Cambrian/Generated/OwnedSpec.lean")).expect("spec");
    let ladder = |name: &str| {
        let proof = spec.split(&format!("theorem {name} :")).nth(1).unwrap_or_else(|| panic!("{name}\n{spec}"));
        proof.split("maxHeartbeats").nth(1).unwrap_or_else(|| panic!("{name}\n{spec}")).to_string()
    };
    let both = "Cambrian.Generated.Pure.same, Cambrian.Generated.Pure.outer]";
    // Reached through the route's guard, and through an argument of the test.
    assert!(ladder("guard").contains(both), "{spec}");
    assert!(ladder("nested_pure_argument").contains(both), "{spec}");
    let number = ladder("number_guard");
    assert!(number.contains("Cambrian.Generated.Pure.plain]") && !number.contains("Pure.same"), "{spec}");
}
