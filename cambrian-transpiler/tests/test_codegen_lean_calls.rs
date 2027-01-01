// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! P4a acceptance — cross-entity sends, deploy, `from Entity`, relaxed L8.

#[path = "harness/tools.rs"]
mod tools;

use cambrian_transpiler::ast;
use cambrian_transpiler::codegen::{LeanBackend, OutputBackend};
use cambrian_transpiler::target::Target;
use cambrian_transpiler::validate::{check_lean_target_compat, check_target_compat, Severity};
use cambrian_transpiler::ProgramParser;

fn parse(source: &str) -> ast::Program {
    let mut p = ProgramParser::new()
        .parse(source)
        .expect("fixture must parse");
    ast::normalize_program_types(&mut p);
    p
}

fn extras(source: &str, entity: &str) -> std::collections::HashMap<String, String> {
    let backend = LeanBackend::default();
    let program = parse(source);
    backend
        .extra_files(&program, entity)
        .into_iter()
        .collect()
}

/// The BitVec lowering (`overflow-wrap`); single-file mode defaults to `nat`.
fn extras_bitvec(source: &str, entity: &str) -> std::collections::HashMap<String, String> {
    let backend = LeanBackend { single_file_nat: false, ..LeanBackend::default() };
    let program = parse(source);
    backend
        .extra_files(&program, entity)
        .into_iter()
        .collect()
}

const CROSS_SEND_CAM: &str = include_str!("../../contracts/lean_cross_send.cam");

const DEPLOY_CAM: &str = include_str!("../../contracts/lean_deploy.cam");

#[test]
fn lean_p4a_cross_entity_send_lowers_world_call() {
    let extras = extras(CROSS_SEND_CAM, "Vault");
    let routes = extras
        .get("Cambrian/Generated/VaultRoutes.lean")
        .expect("VaultRoutes.lean");
    assert!(
        routes.contains("Treasury.Routes.credit"),
        "cross-entity typed send must target callee route (P4a):\n{}",
        routes
    );
    assert!(
        routes.contains("Treasury.Routes.credit w"),
        "cross-entity typed send must call callee route with world + identity (P4a):\n{}",
        routes
    );
}

#[test]
fn lean_p4a_relaxed_l8_allows_treasury_address() {
    let prog = parse(CROSS_SEND_CAM);
    let errs: Vec<_> = check_lean_target_compat(&prog)
        .into_iter()
        .filter(|d| d.severity == Severity::Error && d.code == "L8")
        .collect();
    assert!(
        errs.is_empty(),
        "L8 must allow typed sends to in-program entities (P4a): {:?}",
        errs
    );
}

#[test]
fn lean_p4a_deploy_lowers_world_with() {
    let extras = extras(DEPLOY_CAM, "Factory");
    let routes = extras
        .get("Cambrian/Generated/FactoryRoutes.lean")
        .expect("FactoryRoutes.lean");
    assert!(
        routes.contains("World.withChild"),
        "deploy must install instance via World.with<Child> (P4a):\n{}",
        routes
    );
    assert!(
        routes.contains("Child.Routes.constructor w_deploy id' deploy_ctx"),
        "deploy must execute the authoritative constructor after installation:\n{}",
        routes
    );
}

#[test]
fn lean_emit_lowers_to_ghost_event_log() {
    // `emit Name(args)` lowers to `Cambrian.WorldState.emit` appending a
    // typed `Cambrian.Generated.Event` constructor to the ghost log, and
    // forces the route onto the world-threaded path (no `-- skipped`).
    let src = include_str!("../../contracts/erc20_events_evm.cam");

    // World module declares the per-program Event inductive with one
    // (entity-prefixed) constructor per declared event.
    let world = extras(src, "Erc20Events")
        .get("Cambrian/Generated/World.lean")
        .cloned()
        .expect("World.lean");
    assert!(
        world.contains("inductive Event where")
            && world.contains("| Erc20Events_Transfer")
            && world.contains("| Erc20Events_Approval"),
        "World must declare an Event constructor per declared event:\n{}",
        world
    );
    assert!(
        world.contains("abbrev World := Cambrian.WorldState Storage Event"),
        "World abbrev must carry the Event log type:\n{}",
        world
    );
    assert!(
        world.contains("events   := []"),
        "World.default must seed an empty event log:\n{}",
        world
    );

    let routes = extras(src, "Erc20Events")
        .get("Cambrian/Generated/Erc20EventsRoutes.lean")
        .cloned()
        .expect("Erc20EventsRoutes.lean");
    assert!(
        routes.contains(
            "Cambrian.WorldState.emit w (Cambrian.Generated.Event.Erc20Events_Transfer ctx.sender to amount)"
        ),
        "emit must append a typed event to the ghost log:\n{}",
        routes
    );
    assert!(
        !routes.contains("skipped: emit"),
        "emit must no longer be dropped to a skipped comment:\n{}",
        routes
    );
}

#[test]
fn lean_call_lowers_to_synchronous_self_invocation() {
    // `call <route>(args)` lowers to a synchronous, same-instance,
    // same-`ctx` invocation of the entity's own route over the committed
    // world (C29). A failing callee reached from a failing caller propagates
    // via `←`.
    let src = include_str!("../../contracts/lean_call.cam");
    let routes = extras(src, "Accum")
        .get("Cambrian/Generated/AccumRoutes.lean")
        .cloned()
        .expect("AccumRoutes.lean");

    // The total helper is invoked with the *current* inst + ctx (no
    // identity record, no ctx swap, no value), and not dropped.
    assert!(
        routes.contains("Accum.Routes.bump w inst ctx amount"),
        "call must invoke the target route with current inst + ctx:\n{}",
        routes
    );
    assert!(
        !routes.contains("skipped: call"),
        "call must no longer be dropped to a skipped comment:\n{}",
        routes
    );

    // A failing callee, reached from a failing caller, propagates via `←`.
    assert!(
        routes.contains("w := (← Accum.Routes.checkedBump w inst ctx amount)"),
        "failing callee must propagate synchronously via bind (`←`):\n{}",
        routes
    );

    // Callees must be emitted before their callers (Lean has no forward
    // references for plain `def`s).
    let bump_idx = routes.find("def bump ").expect("bump def");
    let bump_twice_idx = routes.find("def bumpTwice ").expect("bumpTwice def");
    let checked_idx = routes.find("def checkedBump ").expect("checkedBump def");
    let guarded_idx = routes.find("def guardedBump ").expect("guardedBump def");
    assert!(
        bump_idx < bump_twice_idx && checked_idx < guarded_idx,
        "call targets must be emitted before their callers:\n{}",
        routes
    );
}

#[test]
fn lean_return_in_send_bearing_route_keeps_payload() {
    // A `return(...)` in a world-threaded (send-bearing) view route must
    // be lowered into the `(w, <payload>)` tail, not dropped to
    // `default` / a placeholder comment.
    let src = include_str!("../../contracts/lean_send_return.cam");
    let routes = extras(src, "Counter")
        .get("Cambrian/Generated/CounterRoutes.lean")
        .cloned()
        .expect("CounterRoutes.lean");

    assert!(
        routes.contains("(w, bv)"),
        "send-bearing route must return the captured payload `(w, bv)`:\n{}",
        routes
    );
    assert!(
        !routes.contains("early-return in send-bearing route deferred"),
        "the placeholder return comment must be gone:\n{}",
        routes
    );
    assert!(
        !routes.contains("(w, default)"),
        "the return value must not be dropped to `default`:\n{}",
        routes
    );
}

#[test]
fn lean_effects_inside_conditional_branches_survive() {
    // Effects nested inside an `if`-action of a world-threaded route used
    // to be dropped to `-- skipped: action`. Each branch must now thread
    // `w` so the send/emit/throw survive.
    let src = include_str!("../../contracts/lean_conditional.cam");
    let routes = extras_bitvec(src, "Switch")
        .get("Cambrian/Generated/SwitchRoutes.lean")
        .cloned()
        .expect("SwitchRoutes.lean");

    assert!(
        !routes.contains("skipped: action"),
        "conditional branches must no longer drop their effects:\n{}",
        routes
    );
    assert!(
        routes.contains("Cambrian.WorldState.transfer"),
        "the transfer inside the `then` branch must survive:\n{}",
        routes
    );
    assert!(
        routes.contains("Cambrian.WorldState.emit w (Cambrian.Generated.Event.Switch_Toggled"),
        "the emits inside both branches must survive:\n{}",
        routes
    );
    // Send-bearing route (`ping`): the transfer inside the branch updates
    // the mutable world and fail-propagates.
    assert!(
        routes.contains("    if (n > (0 : BitVec 64)) then\n      w := Cambrian.WorldState.emit w")
            && routes.contains("      w ← (if Cambrian.Generated.World.claimed w dest then (match Cambrian.WorldState.transfer w (Switch.address inst) dest")
            && routes.contains(".error (Cambrian.WorldState.transferThrowCode e)"),
        "send-bearing conditional must update `w` in the branch and fail-propagate transfer:\n{}",
        routes
    );
    // Fail route (`guard`) threads each branch in the Except monad and a
    // branch `throw` propagates via `←`.
    assert!(
        routes.contains("throw (Cambrian.ThrowCode.ofNat 2)"),
        "fail-mode conditional must keep the branch throw:\n{}",
        routes
    );
    // `bare` has no route-level fail surface — its only `throw` is nested
    // inside the `if`, yet `route_fail_mode` recurses so the signature is
    // `RouteResult`-wrapped and the throw is emitted (not dropped).
    assert!(
        routes.contains("def bare")
            && routes.contains("def bare")
            && routes.split("def bare").nth(1).map_or(false, |tail| {
                let sig_end = tail.find(":=").unwrap_or(tail.len());
                tail[..sig_end].contains("Cambrian.RouteResult")
            }),
        "throw nested in a conditional must make `bare` a `RouteResult` fail surface:\n{}",
        routes
    );
    assert!(
        routes.contains("throw (Cambrian.ThrowCode.ofNat 7)"),
        "the conditional-nested throw in `bare` must be emitted, not dropped:\n{}",
        routes
    );
    // `throw TooLow(n)` (custom error in a send-bearing route's `else`)
    // lowers to the declared error with its exact argument, never a
    // name-derived number or a `TODO`/`skipped` comment.
    assert!(
        routes.contains(
            "throw (Cambrian.ThrowCode.custom \"TooLow\" [Cambrian.ErrorArg.unsigned 64 (n).toNat])"
        ),
        "custom error `TooLow` must carry its argument:\n{}",
        routes
    );
    assert!(
        !routes.contains("ThrowCode.ofNat 0")
            && !routes.contains("TODO(P4): CustomErr"),
        "custom errors must not fall back to the ofNat 0 placeholder:\n{}",
        routes
    );
}

#[test]
fn lean_conditional_only_return_keeps_payload() {
    // A view route whose only `return(...)` lives inside a conditional
    // must lift its payload into a value-producing `if … then … else …`
    // term rather than collapsing to `(s, default)` / `(w, default)`.

    // Non-threaded path: `classify` on the `Switch` entity.
    let switch_routes = extras(include_str!("../../contracts/lean_conditional.cam"), "Switch")
        .get("Cambrian/Generated/SwitchRoutes.lean")
        .cloned()
        .expect("SwitchRoutes.lean");
    let classify = switch_routes
        .split("def classify")
        .nth(1)
        .map(|t| t.split("\n\n").next().unwrap_or(t).to_string())
        .expect("classify def");
    assert!(
        classify.contains("if (n > 100) then\n      return (w, 2)\n    else\n      if (n > 0) then"),
        "classify must lift its nested returns into an if/else payload term:\n{}",
        classify
    );
    assert!(
        !classify.contains("(s, default)"),
        "classify's payload must not collapse to `default`:\n{}",
        classify
    );

    // World-threaded path: `kickThenChoose` on the `Counter` entity
    // captures `bv` then returns it from inside a conditional.
    let counter_routes = extras(include_str!("../../contracts/lean_send_return.cam"), "Counter")
        .get("Cambrian/Generated/CounterRoutes.lean")
        .cloned()
        .expect("CounterRoutes.lean");
    let kick = counter_routes
        .split("def kickThenChoose")
        .nth(1)
        .map(|t| t.split("\n\n").next().unwrap_or(t).to_string())
        .expect("kickThenChoose def");
    assert!(
        kick.contains("let (_cam_w1, bv) := Counter.Routes.bumped w id' ctx' n")
            && kick.contains("if (n > 0) then\n      return (w, bv)\n    else\n      return (w, 0)"),
        "kickThenChoose must return its captured payload from the conditional:\n{}",
        kick
    );
    assert!(
        !kick.contains("(w, default)"),
        "kickThenChoose's payload must not collapse to `default`:\n{}",
        kick
    );
}

#[test]
fn lean_throw_inside_for_loop_propagates() {
    // A `throw` nested inside a `for` loop must propagate, not be dropped
    // to `-- skipped: action-level for-loop`. `route_fail_mode` recurses
    // into the loop, so the route is a `RouteResult` fail surface and the
    // loop must fold *monadically* (`foldlM`) in the failure monad —
    // both on the non-threaded (`s`) and world-threaded (`w`) paths. The
    // world-threaded case previously emitted invalid Lean (`throw` inside
    // `Id.run do`).
    let routes = extras(include_str!("../../contracts/lean_conditional.cam"), "Switch")
        .get("Cambrian/Generated/SwitchRoutes.lean")
        .cloned()
        .expect("SwitchRoutes.lean");

    assert!(
        !routes.contains("skipped: action-level for-loop"),
        "for-loop bodies that can fail must no longer be dropped:\n{}",
        routes
    );

    // `scanAll`: a `for` loop in the Except monad keeps the branch throw.
    let scan = routes
        .split("def scanAll")
        .nth(1)
        .map(|t| {
            t.split("\n\nattribute [cambrian_route_simp] scanAll")
                .next()
                .unwrap_or(t)
                .to_string()
        })
        .expect("scanAll def");
    assert!(
        scan.contains("for x in items do") && scan.contains("throw (Cambrian.ThrowCode.ofNat 8)"),
        "scanAll must loop in the Except monad and keep its loop throw:\n{}",
        scan
    );

    // `broadcast`: the loop updates the mutable world in the Except monad
    // (not `Id.run do`, which cannot throw), so the branch throw and the
    // transfer revert propagate.
    let bc = routes
        .split("def broadcast")
        .nth(1)
        .map(|t| {
            t.split("\n\nattribute [cambrian_route_simp] broadcast")
                .next()
                .unwrap_or(t)
                .to_string()
        })
        .expect("broadcast def");
    assert!(
        bc.contains("for r in recipients do")
            && bc.contains("w ← (if Cambrian.Generated.World.claimed w r then (match Cambrian.WorldState.transfer")
            && !bc.contains("Id.run"),
        "broadcast must loop over `w` in the Except monad (no `Id.run`):\n{}",
        bc
    );
    assert!(
        bc.contains("throw (Cambrian.ThrowCode.ofNat 11)"),
        "broadcast must keep the `else`-branch throw inside the loop:\n{}",
        bc
    );
}

#[test]
fn lean_l11_internal_call_to_failing_route_requires_fail_surface() {
    // Nested `call` to a failing helper auto-promotes the wrapper to a
    // fail surface (T-X-010 / T-VAL-003) — that shape is *not* L11.
    let call_promoted = r#"
entity E {
    routes {
        init create() => []
        wrap(n: u64) => [ call risky(n) ]
        private risky(n: u64) where n < 10 : throw 2 => []
    }
    m_x: u64 { in create() => 0  in risky(n) => m_x + n }
}
"#;
    let errs: Vec<_> = check_lean_target_compat(&parse(call_promoted))
        .into_iter()
        .filter(|d| d.code == "L11")
        .collect();
    assert!(
        errs.is_empty(),
        "call-wrapper auto-promotion must clear L11: {:?}",
        errs
    );

    // Fire-and-forget self-send to a failing route still uses silent
    // recovery unless the caller is a fail surface — that remains L11.
    let bad = r#"
entity E {
    routes {
        init create() => []
        wrap(n: u64) => [ risky(n) ~> E.address() ]
        private risky(n: u64) where n < 10 : throw 2 => []
    }
    m_x: u64 { in create() => 0  in risky(n) => m_x + n }
}
"#;
    let errs: Vec<_> = check_lean_target_compat(&parse(bad))
        .into_iter()
        .filter(|d| d.code == "L11" && d.severity == Severity::Error)
        .collect();
    assert_eq!(errs.len(), 1, "expected one L11 error, got: {:?}", errs);

    // Making the caller a fail surface (its own `where`) clears L11.
    let ok = r#"
entity E {
    routes {
        init create() => []
        wrap(n: u64) where n > 0 : throw 1 => [ risky(n) ~> E.address() ]
        private risky(n: u64) where n < 10 : throw 2 => []
    }
    m_x: u64 { in create() => 0  in risky(n) => m_x + n }
}
"#;
    let errs: Vec<_> = check_lean_target_compat(&parse(ok))
        .into_iter()
        .filter(|d| d.code == "L11")
        .collect();
    assert!(errs.is_empty(), "fail-surface caller must clear L11: {:?}", errs);
}

#[test]
fn lean_e26_rescue_errors_unsupported() {
    let src = include_str!("../../contracts/bouncer.cam");
    let errs: Vec<_> = check_target_compat(&parse(src), Target::Lean, false)
        .into_iter()
        .filter(|d| d.code == "E26" && d.severity == Severity::Error)
        .collect();
    assert!(
        !errs.is_empty(),
        "rescue routes must raise E26 on Lean (Acki Nacki-only bounce)",
    );
    let l12: Vec<_> = check_lean_target_compat(&parse(src))
        .into_iter()
        .filter(|d| d.code == "L12")
        .collect();
    assert!(l12.is_empty(), "L12 is superseded by E26: {:?}", l12);
}

#[test]
fn lean_phased_deploy_only_route_threads_world() {
    // Regression: a phased route whose only effect is a `deploy` (no
    // `~>` send) must still take the world-threaded path so the deploy
    // is lowered, instead of being dropped to a `-- skipped` comment.
    let src = r#"
entity Child {
    identity m_id: u64
    routes {
        constructor() => []
    }
}

entity Factory {
    m_count: u64 { in spawn(_) =>
        prep: m_count + 1
    }
    routes {
        constructor() => []
        spawn(id: u64) => [
            prep: []
            launch: [
                deploy Child(id)
            ]
        ]
    }
}
"#;
    let extras = extras(src, "Factory");
    let routes = extras
        .get("Cambrian/Generated/FactoryRoutes.lean")
        .expect("FactoryRoutes.lean");
    assert!(
        routes.contains("World.withChild"),
        "phased deploy-only route must install instance via World.with<Child>:\n{}",
        routes
    );
    assert!(
        !routes.contains("skipped: deploy"),
        "phased deploy must not be dropped to a skipped comment:\n{}",
        routes
    );
    // The phase transform must still precede the deploy (transform-then-effect).
    let count_idx = routes
        .find("m_count :=")
        .expect("prep-phase transform must be emitted");
    let deploy_idx = routes
        .find("World.withChild")
        .expect("deploy must be emitted");
    assert!(
        count_idx < deploy_idx,
        "prep-phase transform must precede the launch-phase deploy:\n{}",
        routes
    );
}

#[test]
fn lean_phased_no_send_route_threads_inst_and_from_check() {
    // Regression: a phased route *without* sends takes the per-phase
    // `def` path. Those phase fns must (a) accept `inst` in scope (the
    // member-transform / per-phase-`where` calls reference it) and
    // (b) the entry point must still emit the `from`-clause sender
    // check. Both were previously broken/missing on this path.
    let src = r#"
entity Gated {
    identity m_owner: address
    m_count: u64 { in bump(_) =>
        prep: m_count + 1
    }
    routes {
        constructor() => []
        bump(n: u64)
            from m_owner : throw 7
        => [
            prep: []
            done: []
        ]
    }
}
"#;
    let extras = extras(src, "Gated");
    let routes = extras
        .get("Cambrian/Generated/GatedRoutes.lean")
        .expect("GatedRoutes.lean");
    // The phase commit passes `inst` to the member transform.
    assert!(
        routes.contains("Gated.Members.M_m_count.bump_prep s ctx w.block inst n"),
        "phase commit must pass `inst`:\n{}",
        routes
    );
    // `from m_owner` sender check must be present on the entry point.
    assert!(
        routes.contains("ctx.sender == inst.m_owner")
            && routes.contains("Cambrian.ThrowCode.ofNat 7"),
        "phased route must still emit the `from` sender check:\n{}",
        routes
    );
}

#[test]
fn lean_p4a_from_entity_emits_sender_check() {
    let from_src = format!(
        "{}\n{}",
        include_str!("../../contracts/det_guardian.cam"),
        include_str!("../../contracts/det_locker.cam"),
    );
    let extras = extras(&from_src, "Locker");
    let routes = extras
        .get("Cambrian/Generated/LockerRoutes.lean")
        .expect("LockerRoutes.lean");
    assert!(
        routes.contains("acceptPing"),
        "Locker must emit acceptPing route (P4a):\n{}",
        routes
    );
    assert!(
        routes.contains("ctx.sender"),
        "from Guardian(m_id) must compare msg.sender (P4a):\n{}",
        routes
    );
    assert!(
        routes.contains("Guardian.address")
            || routes.contains("ctx.sender == s.m_id"),
        "from Guardian(m_id) must compare to CREATE2 address or identity member (P4a):\n{}",
        routes
    );
}

#[test]
fn lean_p4d_l8_accepts_dynamic_dest_via_dispatch() {
    // P4d: `~> dest` where `dest : address` is now lowered through the
    // generated `Cambrian.Generated.Dispatch.Untyped.<msg>` opaque axiom
    // when *some* in-program entity exposes a route matching `<msg>`.
    // The previous L8 rejection has been lifted; a truly unknown message
    // still errors below.
    let accepted = r#"
entity E {
    routes {
        init create() => []
        bad(dest: address) => [
            ping() ~> dest
        ]
        ping() => []
    }
    m_x: u64 { in create() => 0 }
}
"#;
    let prog = parse(accepted);
    let errs: Vec<_> = check_lean_target_compat(&prog)
        .into_iter()
        .filter(|d| d.code == "L8" && d.severity == Severity::Error)
        .collect();
    assert!(
        errs.is_empty(),
        "P4d: plain-address ~> dest with matching in-program route must lower via the dispatch axiom, not error L8:\n{:?}",
        errs,
    );

    // `wat` isn't defined anywhere → the axiom can't be synthesised.
    // Validator still rejects the send to keep the failure mode local
    // to codegen (no axiom-omitted Lean module emitted blindly).
    let rejected = r#"
entity E {
    routes {
        init create() => []
        bad(dest: address) => [
            wat() ~> dest
        ]
    }
    m_x: u64 { in create() => 0 }
}
"#;
    let prog = parse(rejected);
    let errs: Vec<_> = check_lean_target_compat(&prog)
        .into_iter()
        .filter(|d| d.code == "L8" && d.severity == Severity::Error)
        .collect();
    assert!(
        !errs.is_empty(),
        "P4d: ~> dest must still error L8 when no in-program route matches the message name",
    );
}

#[test]
fn lean_l18_refuses_error_payloads_lean_cannot_compare() {
    let src = r#"
entity E {
    error Keyed(m: HashMap<address, u64>);
    error Fine(n: u64);
    routes {
        init create() => []
        bad(n: u64) where n < 10 : throw Keyed(m_m) => []
        good(n: u64) where n < 10 : throw Fine(n) => []
    }
    m_m: HashMap<address, u64> { in create() => {} }
}
"#;
    let errs: Vec<_> = check_lean_target_compat(&parse(src))
        .into_iter()
        .filter(|d| d.code == "L18")
        .collect();
    assert_eq!(errs.len(), 1, "only the HashMap payload is refused: {:?}", errs);
    assert!(
        errs[0].message.contains("'Keyed'") && errs[0].message.contains("HashMap"),
        "L18 must name the error and the offending type: {:?}",
        errs
    );
    assert_eq!(errs[0].severity, Severity::Error);
}

/// Transpiles `tests/fixtures/lean_error_payloads` with each numerics mode,
/// builds it, and checks the proofs that pin the exact payloads and that the
/// generated `expect throw Name(args)` / `expect panic` statements hold.
#[test]
fn lean_error_payloads_are_exact_in_lake() {
    if !tools::env_flag("CAMBRIAN_TEST_LEAN_BUILD") || !tools::has_lake() {
        eprintln!("skipping lean_error_payloads: set CAMBRIAN_TEST_LEAN_BUILD=1 with lake on PATH");
        return;
    }
    let fixture = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/lean_error_payloads");
    let run = |cmd: &mut std::process::Command, what: &str| {
        let out = cmd.output().unwrap_or_else(|e| panic!("{what}: {e}"));
        assert!(
            out.status.success(),
            "{what} failed:\n{}{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        String::from_utf8_lossy(&out.stdout).into_owned()
    };
    for (yaml, proofs) in [
        ("project.lean.yaml", "Payloads.lean"),
        ("project.nat.yaml", "PayloadsNat.lean"),
    ] {
        let dir = std::env::temp_dir().join(format!("cambrian-lean-error-payloads-{}-{yaml}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        for f in ["Payloads.cam", "Panics.cam", yaml, proofs] {
            std::fs::copy(fixture.join(f), dir.join(f)).unwrap();
        }
        run(
            std::process::Command::new(env!("CARGO_BIN_EXE_cambrian-transpiler")).arg("--project").arg(dir.join(yaml)),
            "transpile",
        );
        let lean = dir.join("lean");
        run(std::process::Command::new("lake").arg("build").current_dir(&lean), "lake build");
        let log = run(
            std::process::Command::new("lake").args(["env", "lean"]).arg(dir.join(proofs)).current_dir(&lean),
            proofs,
        );
        assert!(!log.contains("sorryAx"), "{proofs} depends on sorry:\n{log}");
    }
}

fn transpile_abi_fixture(yaml: &str) -> std::path::PathBuf {
    transpile_fixture_yaml("lean_abi_encoding", &["Hashes.cam", "Hashes.lean", "HashesBitVec.lean"], yaml)
}

/// Copy `files` and the fixture's own `yaml` into a scratch dir and transpile.
fn transpile_fixture_yaml(name: &str, files: &[&str], yaml: &str) -> std::path::PathBuf {
    let fixture = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures").join(name);
    // Tests run in parallel and may transpile the same yaml: one dir per call.
    static N: std::sync::atomic::AtomicU32 = std::sync::atomic::AtomicU32::new(0);
    let n = N.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("cambrian-{name}-{}-{n}-{yaml}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    for f in files.iter().copied().chain([yaml]) {
        std::fs::copy(fixture.join(f), dir.join(f)).unwrap();
    }
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_cambrian-transpiler"))
        .arg("--project")
        .arg(dir.join(yaml))
        .output()
        .unwrap();
    assert!(out.status.success(), "transpile failed:\n{}", String::from_utf8_lossy(&out.stderr));
    dir
}

/// `hashOf` / `evm::keccak256*` hash the exact Solidity ABI bytes when every
/// argument type is known and an `abstractEncoding` when one has no exact
/// serializer.
#[test]
fn lean_hash_inputs_follow_the_source_types() {
    let dir = transpile_abi_fixture("project.yaml");
    let gen = std::fs::read_to_string(dir.join("lean/Cambrian/Generated/Hashes.lean")).unwrap();
    let evm = std::fs::read_to_string(dir.join("lean/Cambrian/Evm.lean")).unwrap();
    assert!(
        gen.contains(
            "(Cambrian.keccakBytes (Cambrian.abstractEncoding .structured [(.enumeration .program \"Kind\"), (.integer 64 false)] (k, x)))"
        ),
        "an enum argument has no exact serializer:\n{gen}"
    );
    // P11b-6f: a transform's `let` binder is typed by the checked IR, so its
    // hash is exact bytes too (it kept the opaque `hashOf2` before).
    assert!(
        gen.contains("Cambrian.AbiTuplePart.staticPart (Cambrian.abiPackedNat 32 (k)), Cambrian.AbiTuplePart.staticPart (Cambrian.abiPackedNat 32 (s.m_owner).toNat)"),
        "a `let` binder hashes exact bytes:\n{gen}"
    );
    assert!(!gen.contains("Cambrian.hashOf"), "no opaque hash is left:\n{gen}");
    assert!(!gen.contains("Cambrian.keccak256Packed"), "packed inputs are exact bytes:\n{gen}");
    assert_eq!(gen.matches("Cambrian.keccakBytes").count(), 10, "{gen}");
    for decl in ["def abiEncodeTuple", "opaque abstractEncoding", "opaque keccakBytes", "opaque sha256PackedHost"] {
        assert!(evm.contains(decl), "Evm.lean lacks `{decl}`");
    }
}

/// The pinned inputs in `Hashes.lean` / `HashesBitVec.lean` are
/// `cast abi-encode [--packed]` output; the proofs check the generated member
/// transforms hash exactly those bytes under both numerics.
#[test]
fn lean_hash_inputs_are_exact_abi_bytes_in_lake() {
    if !tools::env_flag("CAMBRIAN_TEST_LEAN_BUILD") || !tools::has_lake() {
        eprintln!("skipping lean_abi_encoding: set CAMBRIAN_TEST_LEAN_BUILD=1 with lake on PATH");
        return;
    }
    for (yaml, out, proofs) in [
        ("project.yaml", "lean", "Hashes.lean"),
        ("project.bitvec.yaml", "lean-bitvec", "HashesBitVec.lean"),
    ] {
        let dir = transpile_abi_fixture(yaml);
        let lean = dir.join(out);
        for (args, what) in [(vec!["build".to_string()], "lake build".to_string()), (
            vec!["env".into(), "lean".into(), dir.join(proofs).display().to_string()],
            proofs.to_string(),
        )] {
            let o = std::process::Command::new("lake").args(&args).current_dir(&lean).output().unwrap();
            let log = format!("{}{}", String::from_utf8_lossy(&o.stdout), String::from_utf8_lossy(&o.stderr));
            assert!(o.status.success(), "{what} failed:\n{log}");
            assert!(!log.contains("sorry"), "{what} depends on sorry:\n{log}");
        }
    }
}

/// Under `nat` an address stays `Cambrian.Address` (`BitVec 160`); a cast to an
/// integer type reads its value instead of leaving a mistyped address.
#[test]
fn lean_nat_address_casts_read_the_value() {
    let src = r#"
pure fn before(a: address, b: address) -> bool { (a as U256) < (b as U256) }
entity A {
    routes {
        view low(a: address) -> u64 => [ return(a as u64) ]
        view lt(a: address, b: address) -> bool => [ return(before(a, b)) ]
    }
}
"#;
    let dir = std::env::temp_dir().join(format!("cambrian-lean-nat-address-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("a.cam"), src).unwrap();
    std::fs::write(
        dir.join("project.yaml"),
        "name: a\ntarget: lean\nsources: [a.cam]\nlean:\n  numerics: nat\n",
    )
    .unwrap();
    let project = cambrian_transpiler::project::Project::load(&dir.join("project.yaml")).unwrap();
    let files: std::collections::HashMap<String, String> =
        LeanBackend::default().gen_project(&project).into_iter().collect();
    let _ = std::fs::remove_dir_all(&dir);
    let routes = &files["Cambrian/Generated/ARoutes.lean"];
    let pure = &files["Cambrian/Generated/Pure.lean"];
    assert!(routes.contains("return (w, (a).toNat)"), "{routes}");
    assert!(pure.contains("((a).toNat < (b).toNat)"), "{pure}");
}

#[test]
fn lean_init_call_under_another_sender_meets_the_factory_owner_guard() {
    let src = r#"
entity Vault {
    routes {
        #[factory_only] constructor(o: address) => []
    }
    m_owner: address { in constructor(o) => o }
}
test "attacker deploys" for Vault {
    msg { sender: 0x00000000000000000000000000000000000000aa }
    call constructor(0x00000000000000000000000000000000000000bb)
    expect throw platform::FactoryUnauthorized
}
test "owner deploys" for Vault {
    call constructor(0x00000000000000000000000000000000000000bb)
    expect m_owner == 0x00000000000000000000000000000000000000bb
}
test "attacker re-initializes" for Vault {
    call constructor(0x00000000000000000000000000000000000000bb)
    msg { sender: 0x00000000000000000000000000000000000000aa }
    call constructor(0x00000000000000000000000000000000000000cc)
    expect throw platform::AlreadyInitialized
}
property "any sender deploys" for Vault ctx { msg::sender: * } {
    call constructor(0x00000000000000000000000000000000000000bb)
    expect m_owner == 0x00000000000000000000000000000000000000bb
}
"#;
    let dir = std::env::temp_dir().join(format!("cambrian-lean-factory-guard-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("v.cam"), src).unwrap();
    std::fs::write(
        dir.join("project.yaml"),
        "name: v\ntarget: lean\nsources: [v.cam]\ndeterministic_addresses: true\n",
    )
    .unwrap();
    let project = cambrian_transpiler::project::Project::load(&dir.join("project.yaml")).unwrap();
    let files: std::collections::HashMap<String, String> =
        LeanBackend::default().gen_project(&project).into_iter().collect();
    let _ = std::fs::remove_dir_all(&dir);
    let spec = &files["Cambrian/Generated/VaultSpec.lean"];
    let guarded = "match (if ctx.sender = Cambrian.MsgCtx.default.sender then Except.ok (Vault.Routes.constructor w inst ctx (187 : Cambrian.Address)) else Except.error (Cambrian.ThrowCode.ofNat 90001) : Cambrian.RouteResult _) with";
    assert_eq!(spec.matches(guarded).count(), 2, "{spec}");
    assert!(spec.contains("thrown_0 = Cambrian.ThrowCode.ofNat 90001"), "{spec}");
    assert!(spec.contains("  let w := Vault.Routes.constructor w inst ctx (187 : Cambrian.Address)\n"), "{spec}");

    let l5 = |src: &str| -> Vec<String> {
        check_target_compat(&parse(src), Target::Lean, true)
            .into_iter()
            .filter(|d| d.code == "L5")
            .map(|d| d.message)
            .collect()
    };
    let guarded_only = l5(src);
    assert_eq!(guarded_only.len(), 1, "{guarded_only:#?}");
    assert!(guarded_only[0].contains("'attacker re-initializes'"), "{guarded_only:#?}");
    let owner = src.replace("    msg { sender: 0x00000000000000000000000000000000000000aa }\n", "");
    assert_eq!(l5(&owner).len(), 2);
}

const CALL_LOG_CAM: &str = include_str!("fixtures/lean_call_log/Effects.cam");

/// P9-2: every send, raw transfer and deploy appends a call-log entry at the
/// route's depth before it runs, and the callee runs one level deeper.
#[test]
fn lean_calls_append_to_the_call_log() {
    let files = extras(CALL_LOG_CAM, "Parent");
    let world = &files["Cambrian/Generated/World.lean"];
    for ctor in [
        "inductive Call where\n  | raw\n",
        "  | Peer_hit : (Nat) → Call\n",
        "  | Mid_relay : (Nat) → Call\n",
        "  | deploy_Child : (Nat) → (Nat) → Call\n",
        "  | deploy_Peer : Call\n",
    ] {
        assert!(world.contains(ctor), "missing `{ctor}`:\n{world}");
    }
    assert!(world.contains("abbrev World := Cambrian.WorldState Storage Event Call"), "{world}");
    assert!(world.contains("calls    := [] }"), "{world}");
    let routes = &files["Cambrian/Generated/ParentRoutes.lean"];
    for line in [
        // A message without a value carries `msg.value = 0`, as on EVM.
        "let ctx' := { ctx with sender := Parent.address inst, value := 0#256, depth := ctx.depth + 1 }",
        "w := Cambrian.WorldState.logCall w { depth := ctx.depth, source := Parent.address inst, target := Peer.address id', value := 0#256, kind := (Cambrian.Generated.Call.Peer_hit n) }",
        "kind := Cambrian.Generated.Call.raw }",
        "let deploy_ctx := { ctx with sender := Parent.address inst, value := 0#256, depth := ctx.depth + 1 }",
        "kind := (Cambrian.Generated.Call.deploy_Child _cam_deploy_arg1 _cam_deploy_arg2) }",
    ] {
        assert!(routes.contains(line), "missing `{line}`:\n{routes}");
    }
    let spec = &files["Cambrian/Generated/ParentSpec.lean"];
    assert!(spec.contains("let calls_0 := w.calls.length"), "{spec}");
    assert!(
        spec.contains("Cambrian.Effect.Matches [Cambrian.Effect.anyRun, Cambrian.Effect.msg (Peer.address (Peer.Identity.mk)) (Cambrian.Generated.Call.Peer_hit 3)] (Cambrian.WorldState.directCalls w calls_0 ctx.depth)"),
        "{spec}"
    );
    assert!(spec.contains("Cambrian.Effect.deploy (Cambrian.Generated.Call.deploy_Child 1 7)"), "{spec}");
    assert!(!spec.contains("balanceOf") && !spec.contains(":= False"), "{spec}");
}

/// The generated `expect effects` statements of `tests/fixtures/lean_call_log`
/// hold, and the list is exact: `Effects.lean` proves them without `sorry`.
#[test]
fn lean_expect_effects_statements_hold_in_lake() {
    if !tools::env_flag("CAMBRIAN_TEST_LEAN_BUILD") || !tools::has_lake() {
        eprintln!("skipping lean_call_log: set CAMBRIAN_TEST_LEAN_BUILD=1 with lake on PATH");
        return;
    }
    let fixture = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/lean_call_log");
    let dir = std::env::temp_dir().join(format!("cambrian-lean-call-log-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    for f in ["Effects.cam", "Effects.lean", "project.yaml"] {
        std::fs::copy(fixture.join(f), dir.join(f)).unwrap();
    }
    let run = |cmd: &mut std::process::Command, what: &str| {
        let out = cmd.output().unwrap_or_else(|e| panic!("{what}: {e}"));
        let log = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        assert!(out.status.success(), "{what} failed:\n{log}");
        log
    };
    run(
        std::process::Command::new(env!("CARGO_BIN_EXE_cambrian-transpiler")).arg("--project").arg(dir.join("project.yaml")),
        "transpile",
    );
    let lean = dir.join("lean");
    run(std::process::Command::new("lake").arg("build").current_dir(&lean), "lake build");
    let log = run(
        std::process::Command::new("lake").args(["env", "lean"]).arg(dir.join("Effects.lean")).current_dir(&lean),
        "Effects.lean",
    );
    assert!(!log.contains("sorry") && !log.contains("error"), "Effects.lean:\n{log}");
}

fn transpile_fixture(fixture: &str, files: &[&str], yaml: &str) -> (std::path::PathBuf, String) {
    let src = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures").join(fixture);
    let dir = std::env::temp_dir().join(format!("cambrian-{fixture}-{}-{}", std::process::id(), yaml.len()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    for f in files {
        std::fs::copy(src.join(f), dir.join(f)).unwrap();
    }
    std::fs::write(dir.join("project.yaml"), yaml).unwrap();
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_cambrian-transpiler"))
        .arg("--project")
        .arg(dir.join("project.yaml"))
        .output()
        .unwrap();
    let log = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    (dir, log)
}

/// P9-3: calls outside the program go through `Cambrian.Generated.Host`; only
/// routes that reach one take it, and `Host.Respects` states the summaries.
#[test]
fn lean_outside_calls_go_through_the_host() {
    let yaml = std::fs::read_to_string(
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/lean_host/project.yaml"),
    )
    .unwrap();
    let (dir, log) = transpile_fixture("lean_host", &["Host.cam"], &yaml);
    let gen = dir.join("lean/Cambrian/Generated");
    assert!(!gen.join("Extern.lean").exists() && !gen.join("Dispatch.lean").exists(), "{log}");
    let host = std::fs::read_to_string(gen.join("Host.lean")).unwrap_or_else(|_| panic!("no Host.lean:\n{log}"));
    for field in [
        "  Token_balanceOf : Cambrian.Generated.World → Cambrian.MsgCtx → Cambrian.Address → (Cambrian.Address) → Except Cambrian.ThrowCode (Cambrian.Generated.World × Nat)\n",
        "  Token_transfer : Cambrian.Generated.World → Cambrian.MsgCtx → Cambrian.Address → (Cambrian.Address) → (Nat) → Except Cambrian.ThrowCode (Cambrian.Generated.World)\n",
        "  Pool_sync : Cambrian.Generated.World → Cambrian.MsgCtx → Cambrian.Address → (Nat) → Except Cambrian.ThrowCode (Cambrian.Generated.World)\n",
        "  raw : Cambrian.Generated.World → Cambrian.MsgCtx → Cambrian.Address → Except Cambrian.ThrowCode (Cambrian.Generated.World)\n",
    ] {
        assert!(host.contains(field), "missing `{field}`:\n{host}");
    }
    // nondet (view default), havoc_others, unreachable; `Pool._: havoc_all` adds nothing.
    assert!(host.contains("host.Token_balanceOf w ctx dest a0 = .ok (w', r) → w' = w)"), "{host}");
    assert!(host.contains("host.Token_transfer w ctx dest a0 a1 = .ok w' → Cambrian.WorldState.AppendsTo w w' ctx.depth ∧ w'.storage = w.storage ∧ w.balances ctx.sender ≤ w'.balances ctx.sender)"), "{host}");
    assert!(host.contains("host.raw w ctx dest = .error (Cambrian.ThrowCode.ofNat 90006))"), "{host}");
    // Every summary keeps the ghost logs append-only; `Pool._: havoc_all` adds nothing else.
    assert!(host.contains("host.Pool_sync w ctx dest a0 = .ok w' → Cambrian.WorldState.AppendsTo w w' ctx.depth)"), "{host}");
    // Program code the model does not run: always `havoc_all`, whatever the
    // summaries say (`raw_transfers: unreachable` covers foreign code only).
    assert!(host.contains("host.Pool_sync_inProgram w ctx dest a0 = .ok w' → Cambrian.WorldState.AppendsTo w w' ctx.depth)"), "{host}");
    assert!(host.contains("host.rawInProgram w ctx dest = .ok w' → Cambrian.WorldState.AppendsTo w w' ctx.depth)"), "{host}");
    // The witness the Plausible overlay instantiates the host at: it keeps the
    // world, except where the summary is `unreachable`; `lake` checks the proof.
    for field in [
        "Token_balanceOf := fun w _ _ _ => .ok (w, Inhabited.default)",
        "Token_transfer := fun w _ _ _ _ => .ok w",
        "raw := fun w _ _ => .error (Cambrian.ThrowCode.ofNat 90006)",
        "rawInProgram := fun w _ _ => .ok w",
        "theorem Host.respecting_respects : Host.respecting.Respects := by",
    ] {
        assert!(host.contains(field), "missing `{field}`:\n{host}");
    }
    let routes = std::fs::read_to_string(gen.join("VaultRoutes.lean")).unwrap();
    for line in [
        "def pay (host : Cambrian.Generated.Host) (w : Cambrian.Generated.World)",
        "let ctx' := { ctx with sender := Vault.address inst, value := 0#256, depth := ctx.depth + 1 }",
        "w := (← host.Token_transfer w ctx' s₀.m_token to amount)",
        "let (_cam_w1, _) ← (match Cambrian.Generated.World.resolvePool w s₀.m_pool with",
        "| some id' => (Except.ok (Pool.Routes.sync w id' ctx' n, ()) : Except Cambrian.ThrowCode _)",
        "| none => if Cambrian.Generated.World.claimed w s₀.m_pool then (host.Pool_sync_inProgram w ctx' s₀.m_pool n).map (fun w' => (w', ())) else (host.Pool_sync w ctx' s₀.m_pool n).map (fun w' => (w', ())))",
        "w ← (if Cambrian.Generated.World.claimed w to then (match Cambrian.WorldState.transfer w (Vault.address inst) to (BitVec.ofNat 256 1) with | .ok w' => host.rawInProgram w' ctx' to | .error e => .error (Cambrian.WorldState.transferThrowCode e)) else (match Cambrian.WorldState.transfer w (Vault.address inst) to (BitVec.ofNat 256 1) with | .ok w' => host.raw w' ctx' to | .error e => .error (Cambrian.WorldState.transferThrowCode e)))",
        "def bump (w : Cambrian.Generated.World) (inst : Vault.Identity)",
    ] {
        assert!(routes.contains(line), "missing `{line}`:\n{routes}");
    }
    let spec = std::fs::read_to_string(gen.join("VaultSpec.lean")).unwrap();
    assert_eq!(spec.matches("∀ (host : Cambrian.Generated.Host), Cambrian.Generated.Host.Respects host →").count(), 1, "{spec}");
}

/// F8 checks `lean.external_calls`: unknown summaries and keys are errors,
/// `nondet` over a state-changing route is a warning.
#[test]
fn f8_checks_external_call_summaries() {
    let yaml = "name: f8\ntarget: lean\noutput_dir: lean/\nsources:\n  - Host.cam\nlean:\n  external_calls:\n    default: havoc_sometimes\n    raw_transfers: nondet\n    routes:\n      Token.mint: havoc_all\n      Nobody._: havoc_all\n      Token.transfer: nondet\n      Token.balanceOf: nondet\n      bare: havoc_all\n    surprise: 1\n";
    let (_, log) = transpile_fixture("lean_host", &["Host.cam"], yaml);
    for needle in [
        "error [F8]: lean.external_calls.default: unknown summary 'havoc_sometimes'",
        "warning [F8]: lean.external_calls.raw_transfers: `nondet`",
        "error [F8]: lean.external_calls.routes: 'Token' has no route 'mint'",
        "error [F8]: lean.external_calls.routes: 'Nobody' in 'Nobody._' is neither",
        "warning [F8]: lean.external_calls.routes.Token.transfer: `nondet`",
        "error [F8]: lean.external_calls.routes: key 'bare' is not",
        "unknown key `lean.external_calls.surprise`",
    ] {
        assert!(log.contains(needle), "missing `{needle}`:\n{log}");
    }
    assert!(!log.contains("routes.Token.balanceOf"), "a view may be `nondet`:\n{log}");
}

/// `Host.lean` proves what `unreachable`, `nondet` and `havoc_others` give.
#[test]
fn lean_host_summaries_hold_in_lake() {
    if !tools::env_flag("CAMBRIAN_TEST_LEAN_BUILD") || !tools::has_lake() {
        eprintln!("skipping lean_host: set CAMBRIAN_TEST_LEAN_BUILD=1 with lake on PATH");
        return;
    }
    let yaml = std::fs::read_to_string(
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/lean_host/project.yaml"),
    )
    .unwrap();
    let (dir, log) = transpile_fixture("lean_host", &["Host.cam", "Host.lean"], &yaml);
    let lean = dir.join("lean");
    let run = |cmd: &mut std::process::Command, what: &str| {
        let out = cmd.output().unwrap_or_else(|e| panic!("{what}: {e}"));
        let log = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        assert!(out.status.success(), "{what} failed:\n{log}");
        log
    };
    assert!(lean.join("Cambrian/Generated/Host.lean").exists(), "{log}");
    run(std::process::Command::new("lake").arg("build").current_dir(&lean), "lake build");
    let out = run(
        std::process::Command::new("lake").args(["env", "lean"]).arg(dir.join("Host.lean")).current_dir(&lean),
        "Host.lean",
    );
    assert!(!out.contains("sorry") && !out.contains("error"), "Host.lean:\n{out}");
}

/// `evm::encodeCall` (P12a) is the selector's four bytes followed by the
/// arguments' `abi.encode`, built from the same encoders as the hash inputs.
#[test]
fn lean_encode_call_is_selector_then_abi_words() {
    let dir = transpile_fixture_yaml("encode_call", &["Calls.cam"], "project.yaml");
    let calls = std::fs::read_to_string(dir.join("lean/Cambrian/Generated/Calls.lean")).unwrap();
    assert!(
        calls.contains("(Cambrian.abiPackedNat 4 (sel) ++ Cambrian.abiEncodeTuple [])"),
        "{calls}"
    );
    assert!(
        calls.contains("(Cambrian.abiPackedNat 4 (287454020) ++ Cambrian.abiEncodeTuple [Cambrian.AbiTuplePart.staticPart (Cambrian.abiPackedNat 32 (s.m_owner).toNat)])"),
        "{calls}"
    );
    let pure = std::fs::read_to_string(dir.join("lean/Cambrian/Generated/Pure.lean")).unwrap();
    assert!(pure.contains("def transferData (t : Cambrian.Generated.Types.Transfer) : Cambrian.Bytes :="), "{pure}");
}

/// The `encode_call` proofs check each member transform against the bytes
/// `cast calldata` gives for the same arguments, under `nat` and
/// `overflow-wrap`; the Forge leg is in `test_evm_forge`.
#[test]
fn lean_encode_call_is_exact_calldata_in_lake() {
    if !tools::env_flag("CAMBRIAN_TEST_LEAN_BUILD") || !tools::has_lake() {
        eprintln!("skipping encode_call: set CAMBRIAN_TEST_LEAN_BUILD=1 with lake on PATH");
        return;
    }
    for (yaml, out, proofs) in [
        ("project.yaml", "lean", "Calls.lean"),
        ("project.bitvec.yaml", "lean-bitvec", "CallsBitVec.lean"),
    ] {
        let dir = transpile_fixture_yaml("encode_call", &["Calls.cam", "Calls.lean", "CallsBitVec.lean"], yaml);
        let lean = dir.join(out);
        for (args, what) in [(vec!["build".to_string()], "lake build".to_string()), (
            vec!["env".into(), "lean".into(), dir.join(proofs).display().to_string()],
            proofs.to_string(),
        )] {
            let o = std::process::Command::new("lake").args(&args).current_dir(&lean).output().unwrap();
            let log = format!("{}{}", String::from_utf8_lossy(&o.stdout), String::from_utf8_lossy(&o.stderr));
            assert!(o.status.success(), "{what} failed:\n{log}");
            assert!(!log.contains("sorry"), "{what} depends on sorry:\n{log}");
        }
    }
}

/// Packed `evm::sha256` (P12b) hashes its exact `abi.encodePacked` bytes: the
/// opaque `sha256PackedHost` by default, the FIPS 180-4 `SHA256.digest` (and
/// its module) only under `lean.sha256: concrete`.
#[test]
fn lean_sha256_hashes_the_packed_bytes() {
    let files = ["Digests.cam"];
    let opaque = transpile_fixture_yaml("lean_sha256", &files, "project.opaque.yaml").join("lean-opaque");
    let routes = std::fs::read_to_string(opaque.join("Cambrian/Generated/Digests.lean")).unwrap();
    assert!(routes.contains("(Cambrian.sha256PackedHost (Cambrian.abiPackedNat 32 (x)))"), "{routes}");
    assert!(!routes.contains("SHA256.digest"), "{routes}");
    assert!(!opaque.join("Cambrian/Sha256.lean").exists());
    let prelude = std::fs::read_to_string(opaque.join("Cambrian/Prelude.lean")).unwrap();
    assert!(!prelude.contains("Cambrian.Sha256"), "{prelude}");

    let concrete = transpile_fixture_yaml("lean_sha256", &files, "project.yaml").join("lean");
    let routes = std::fs::read_to_string(concrete.join("Cambrian/Generated/Digests.lean")).unwrap();
    assert!(
        routes.contains("(Cambrian.SHA256.digest ((Cambrian.abiPackedNat 8 (x)) ++ (Cambrian.abiPackedInt 4 (y)) ++ (Cambrian.abiPackedNat 20 (who).toNat) ++ (Cambrian.abiPackedNat 1 (if flag then 1 else 0))))"),
        "{routes}"
    );
    let module = std::fs::read_to_string(concrete.join("Cambrian/Sha256.lean")).unwrap();
    assert!(module.contains("@[irreducible] def digest"), "{module}");
    let prelude = std::fs::read_to_string(concrete.join("Cambrian/Prelude.lean")).unwrap();
    assert!(prelude.contains("import Cambrian.Evm\nimport Cambrian.Sha256\n"), "{prelude}");
}

/// The fixture proofs state, by `decide +kernel` under `nat` and
/// `overflow-wrap`, the `hashlib` digests of the packed bytes; the Forge leg
/// in `test_evm_forge` pins the same digests on EVM.
#[test]
fn lean_sha256_digests_check_in_lake() {
    if !tools::env_flag("CAMBRIAN_TEST_LEAN_BUILD") || !tools::has_lake() {
        eprintln!("skipping lean_sha256: set CAMBRIAN_TEST_LEAN_BUILD=1 with lake on PATH");
        return;
    }
    for (yaml, out, proofs) in [
        ("project.yaml", "lean", "Digests.lean"),
        ("project.bitvec.yaml", "lean-bitvec", "DigestsBitVec.lean"),
    ] {
        let dir = transpile_fixture_yaml("lean_sha256", &["Digests.cam", "Digests.lean", "DigestsBitVec.lean"], yaml);
        let lean = dir.join(out);
        lake_ok(&lean, &["build"]);
        let log = lake_ok(&lean, &["env", "lean", dir.join(proofs).to_str().unwrap()]);
        assert!(!log.contains("sorry"), "{proofs} depends on sorry:\n{log}");
    }
}

fn lake_ok(dir: &std::path::Path, args: &[&str]) -> String {
    let o = std::process::Command::new("lake").args(args).current_dir(dir).output().unwrap();
    let log = format!("{}{}", String::from_utf8_lossy(&o.stdout), String::from_utf8_lossy(&o.stderr));
    assert!(o.status.success(), "lake {args:?} failed:\n{log}");
    log
}

/// Messages for the SHA-256 exactness checker: the FIPS 180-2 examples, every
/// padding boundary around one and two blocks, and longer deterministic ones.
fn sha256_messages() -> Vec<Vec<u8>> {
    let mut msgs = vec![
        b"abc".to_vec(),
        b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq".to_vec(),
        vec![0xff; 64],
    ];
    for len in [0usize, 1, 2, 31, 32, 33, 54, 55, 56, 57, 63, 64, 65, 111, 112, 119, 120, 121, 127, 128, 129, 200, 1000] {
        msgs.push((0..len).map(|i| ((i * 151 + len * 7 + 13) % 256) as u8).collect());
    }
    msgs
}

/// `Cambrian.SHA256.digest` evaluated in Lean against the `sha2` crate. The
/// checker must also reject two mutants: one round constant and the padding.
#[test]
fn lean_sha256_matches_a_reference_implementation() {
    use sha2::{Digest, Sha256};
    if !tools::env_flag("CAMBRIAN_TEST_LEAN_BUILD") || !tools::has_lake() {
        eprintln!("skipping lean_sha256 exactness: set CAMBRIAN_TEST_LEAN_BUILD=1 with lake on PATH");
        return;
    }
    let msgs = sha256_messages();
    let expected: Vec<String> = msgs.iter().map(|m| hex_of(&Sha256::digest(m))).collect();
    let lean_list = msgs
        .iter()
        .map(|m| format!("[{}]", m.iter().map(|b| b.to_string()).collect::<Vec<_>>().join(", ")))
        .collect::<Vec<_>>()
        .join(",\n  ");
    let check = format!(
        "import Cambrian.Sha256\nopen Cambrian.SHA256\n\ndef msgs : List (List (BitVec 8)) := [\n  {lean_list}]\n\n\
         #eval msgs.forM fun m => IO.println (digest m).toHex\n"
    );
    let dir = transpile_fixture_yaml("lean_sha256", &["Digests.cam"], "project.yaml");
    let lean = dir.join("lean");
    std::fs::write(lean.join("Check.lean"), &check).unwrap();
    let run = |lean: &std::path::Path| -> Vec<String> {
        lake_ok(lean, &["build", "Cambrian.Sha256"]);
        let log = lake_ok(lean, &["env", "lean", "Check.lean"]);
        log.lines().map(|l| l.trim().to_string()).filter(|l| l.len() == 64).collect()
    };
    assert_eq!(run(&lean), expected, "Lean SHA-256 disagrees with the reference");

    let module = lean.join("Cambrian/Sha256.lean");
    let original = std::fs::read_to_string(&module).unwrap();
    for (from, to) in [("0x428a2f98", "0x428a2f99"), ("(119 - msg.length % 64)", "(120 - msg.length % 64)")] {
        assert!(original.contains(from), "mutant anchor `{from}` is gone");
        std::fs::write(&module, original.replacen(from, to, 1)).unwrap();
        assert_ne!(run(&lean), expected, "the checker accepts the mutant `{from}` -> `{to}`");
    }
    std::fs::write(&module, original).unwrap();
}

fn hex_of(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

const SHA256_YAML: &str = "name: lean_sha256\ntarget: lean\noutput_dir: out/\nsources:\n  - Digests.cam\n";

/// `lean.sha256` takes `opaque` or `concrete` (F2).
#[test]
fn lean_sha256_setting_is_checked() {
    let yaml = format!("{SHA256_YAML}lean:\n  sha256: fast\n");
    let (_, log) = transpile_fixture("lean_sha256", &["Digests.cam"], &yaml);
    assert!(log.contains("F2") && log.contains("lean.sha256: unknown model 'fast'"), "{log}");
}

/// The predictable profile has no concrete model and refuses packed
/// `evm::sha256` (L16).
#[cfg(feature = "predictable-profile")]
#[test]
fn lean_sha256_on_the_predictable_profile() {
    let base = SHA256_YAML;
    let predictable = format!("{base}lean:\n  emission_profile: predictable\n  sha256: concrete\n");
    let (_, log) = transpile_fixture("lean_sha256", &["Digests.cam"], &predictable);
    assert!(log.contains("'concrete' is not available on the predictable profile"), "{log}");
    let (_, log) = transpile_fixture("lean_sha256", &["Digests.cam"], &format!("{base}lean:\n  emission_profile: predictable\n"));
    assert!(log.contains("L16") && log.contains("`evm::sha256`"), "{log}");
}

/// Receiver resolution (plan `lean-receiver-resolution`): a dynamic send runs
/// the live callee's route; program code the model does not run goes to the
/// host's `_inProgram` fields; a send that would close a cycle stays on the host
/// and does not merge the entities into a `partial def` module.
#[test]
fn lean_dynamic_receivers_resolve_against_the_world() {
    let yaml = std::fs::read_to_string(
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/lean_receiver_resolution/project.yaml"),
    )
    .unwrap();
    let (dir, log) = transpile_fixture("lean_receiver_resolution", &["Resolve.cam"], &yaml);
    let gen = dir.join("lean/Cambrian/Generated");
    let read = |f: &str| std::fs::read_to_string(gen.join(f)).unwrap_or_else(|_| panic!("no {f}:\n{log}"));
    assert!(!gen.join("Routes_Ping_Pong.lean").exists(), "a kept send must not merge `Ping` and `Pong`:\n{log}");
    let world = read("World.lean");
    for needle in [
        "  sink_live : List Sink.Identity\n",
        "def Storage.sink_deployed (s : Storage) (id : Sink.Identity) : Bool :=\n  s.sink_live.contains id\n",
        "sink_live := if w.storage.sink_live.contains id then w.storage.sink_live else w.storage.sink_live ++ [id]",
        "def World.claimed (w : World) (dest : Cambrian.Address) : Bool :=",
        "def World.resolveSink (w : World) (dest : Cambrian.Address) : Option Sink.Identity :=",
    ] {
        assert!(world.contains(needle), "missing `{needle}`:\n{world}");
    }
    assert!(!world.contains("_deployed : "), "occupancy is derived from the live lists:\n{world}");
    let ping = read("PingRoutes.lean");
    assert!(!ping.contains("resolvePong") && !ping.contains("import Cambrian.Generated.PongRoutes"), "{ping}");
    assert!(
        ping.contains("(if Cambrian.Generated.World.claimed w s₀.m_pong then (host.Pong_pong_inProgram w ctx' s₀.m_pong).map (fun w' => (w', ())) else (host.Pong_pong w ctx' s₀.m_pong).map (fun w' => (w', ())))"),
        "{ping}"
    );
    let payer = read("PayerRoutes.lean");
    assert!(payer.contains("import Cambrian.Generated.SinkRoutes"), "{payer}");
    assert_eq!(payer.matches("match Cambrian.Generated.World.resolveSink w to with").count(), 1, "only `pay` runs `receive`:\n{payer}");
    assert!(payer.contains("(Sink.Routes.receive w_call id' ctx', ())"), "{payer}");
    assert_eq!(payer.matches("host.rawInProgram w' ctx' to").count(), 2, "{payer}");
    let host = read("Host.lean");
    for needle in [
        "host.Pong_pong_inProgram w ctx dest = .ok w' → Cambrian.WorldState.AppendsTo w w' ctx.depth)",
        "host.rawInProgram w ctx dest = .ok w' → Cambrian.WorldState.AppendsTo w w' ctx.depth)",
    ] {
        assert!(host.contains(needle), "missing `{needle}`:\n{host}");
    }
}

/// The predictable profile is frozen (R1): no live lists, no resolution.
#[cfg(feature = "predictable-profile")]
#[test]
fn lean_predictable_profile_keeps_dynamic_sends_opaque() {
    let yaml = "name: rr\ntarget: lean\noutput_dir: lean/\nlean:\n  emission_profile: predictable\nsources:\n  - Resolve.cam\n";
    let (dir, log) = transpile_fixture("lean_receiver_resolution", &["Resolve.cam"], yaml);
    let world = std::fs::read_to_string(dir.join("lean/Cambrian/Generated/World.lean")).unwrap_or_else(|_| panic!("{log}"));
    assert!(!world.contains("_live") && !world.contains("World.claimed"), "{world}");
}

/// The wave-06 project of `reference-contracts/`, which the public snapshot omits.
fn bilateral_loans_dir() -> std::path::PathBuf {
    std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../reference-contracts/wave-06/bilateral-collateral-loans")
}

/// Copies the unchanged wave-06 `bilateral-collateral-loans` project, transpiles
/// `yaml` (from the project or the fixture) and builds it with `lake`.
fn bilateral_loans_lean(yaml_from_fixture: Option<&str>) -> (std::path::PathBuf, std::path::PathBuf) {
    let project = bilateral_loans_dir();
    let fixture = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/lean_receiver_resolution");
    let dir = std::env::temp_dir().join(format!(
        "cambrian-bilateral-loans-{}-{}",
        std::process::id(),
        yaml_from_fixture.unwrap_or("project")
    ));
    let _ = std::fs::remove_dir_all(&dir);
    let (yaml, out) = match yaml_from_fixture {
        None => {
            std::fs::create_dir_all(dir.join("cambrian-contracts")).unwrap();
            for f in ["LoanToken.cam", "LoanBook.cam", "LoanBook.tests.cam", "LoanBook.invariant.cam"] {
                std::fs::copy(project.join("cambrian-contracts").join(f), dir.join("cambrian-contracts").join(f)).unwrap();
            }
            std::fs::copy(project.join("project.lean.yaml"), dir.join("project.lean.yaml")).unwrap();
            ("project.lean.yaml", "build/lean")
        }
        Some(yaml) => {
            std::fs::create_dir_all(&dir).unwrap();
            for f in ["LoanToken.cam", "LoanBook.cam"] {
                std::fs::copy(project.join("cambrian-contracts").join(f), dir.join(f)).unwrap();
            }
            std::fs::copy(fixture.join(yaml), dir.join(yaml)).unwrap();
            (yaml, "lean-havoc-others")
        }
    };
    let o = std::process::Command::new(env!("CARGO_BIN_EXE_cambrian-transpiler"))
        .arg("--project")
        .arg(dir.join(yaml))
        .output()
        .unwrap();
    let log = format!("{}{}", String::from_utf8_lossy(&o.stdout), String::from_utf8_lossy(&o.stderr));
    assert!(o.status.success(), "transpile failed:\n{log}");
    let lean = dir.join(out);
    lake_ok(&lean, &["build"]);
    (lean, fixture)
}

/// The pull of `offer` resolves the stored `Address<LoanToken>` to the live
/// token: the generated statement the abstract host made unprovable holds
/// (under distinct scenario addresses), a foreign receiver still goes to the
/// host, and `havoc_others` no longer freezes the program's own tokens.
#[test]
fn lean_receiver_resolution_holds_in_lake() {
    if !tools::env_flag("CAMBRIAN_TEST_LEAN_BUILD") || !tools::has_lake() {
        eprintln!("skipping lean_receiver_resolution: set CAMBRIAN_TEST_LEAN_BUILD=1 with lake on PATH");
        return;
    }
    let clean = |log: &str, what: &str| {
        assert!(!log.contains("sorry") && !log.contains("error"), "{what}:\n{log}");
    };
    let yaml = std::fs::read_to_string(
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/lean_receiver_resolution/project.yaml"),
    )
    .unwrap();
    // A different YAML length gives a different directory from the emission test.
    let yaml = format!("{yaml}# lake\n");
    let (dir, _) = transpile_fixture("lean_receiver_resolution", &["Resolve.cam", "Resolve.lean"], &yaml);
    lake_ok(&dir.join("lean"), &["build"]);
    let log = lake_ok(&dir.join("lean"), &["env", "lean", dir.join("Resolve.lean").to_str().unwrap()]);
    clean(&log, "Resolve.lean");

    if !bilateral_loans_dir().exists() {
        eprintln!("skipping the bilateral-loans proofs: reference-contracts/ is absent (public snapshot)");
        return;
    }
    let (lean, fixture) = bilateral_loans_lean(None);
    let spec = std::fs::read_to_string(lean.join("Cambrian/Generated/LoanBookRoutes.lean")).unwrap();
    assert!(spec.contains("match Cambrian.Generated.World.resolveLoanToken w s₀.m_principal_asset with"), "{spec}");
    let log = lake_ok(&lean, &["env", "lean", fixture.join("Resolution.lean").to_str().unwrap()]);
    clean(&log, "Resolution.lean");
    assert!(
        log.contains("'offer_pull_failure_rolls_back_then_retry_succeeds_holds' depends on axioms: [propext, Classical.choice, Quot.sound]"),
        "Resolution.lean:\n{log}"
    );

    let (lean, fixture) = bilateral_loans_lean(Some("project.havoc_others.yaml"));
    let log = lake_ok(&lean, &["env", "lean", fixture.join("HavocOthers.lean").to_str().unwrap()]);
    clean(&log, "HavocOthers.lean");
    assert!(
        log.contains("'offer_no_longer_freezes_token_storage' depends on axioms: [propext, Classical.choice, Quot.sound]"),
        "HavocOthers.lean:\n{log}"
    );
}

/// A program with one way out has one conjunct in `Host.Respects`; the witness
/// proof must not split it. `lake` checks the proof for every summary.
#[test]
fn lean_host_with_one_field_has_a_witness_proof() {
    let lake = tools::env_flag("CAMBRIAN_TEST_LEAN_BUILD") && tools::has_lake();
    if !lake {
        eprintln!("skipping the lake leg: set CAMBRIAN_TEST_LEAN_BUILD=1 with lake on PATH");
    }
    for summary in ["havoc_all", "havoc_others", "nondet", "unreachable"] {
        let yaml = format!(
            "name: host_one_field\ntarget: lean\noutput_dir: lean/\nsources: [Host.cam]\nlean:\n  external_calls:\n    default: {summary}\n"
        );
        let (dir, log) = transpile_fixture("lean_host_one_field", &["Host.cam"], &yaml);
        let lean = dir.join("lean");
        let host = std::fs::read_to_string(lean.join("Cambrian/Generated/Host.lean"))
            .unwrap_or_else(|_| panic!("no Host.lean:\n{log}"));
        assert!(
            host.contains("theorem Host.respecting_respects : Host.respecting.Respects := by\n  unfold Host.Respects <;> intros"),
            "{summary}:\n{host}"
        );
        if lake {
            let out = std::process::Command::new("lake").arg("build").current_dir(&lean).output().unwrap();
            let log = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
            assert!(out.status.success(), "{summary}: lake build failed:\n{log}");
        }
        let _ = std::fs::remove_dir_all(&dir);
    }
}
