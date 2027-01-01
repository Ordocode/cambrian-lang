// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

use super::solidity::core::types::{declaring_scope, Naming};
use crate::ast::ExprKind;
use super::evm_harness_factory::{
    emit_cambrian_factory_field, emit_cambrian_factory_new, emit_deterministic_project_import,
    emit_factory_deploy_entity, emit_factory_predict_assert,
    factory_deploy_fn_name, format_factory_predict_call, CAMBRIAN_FACTORY_VAR,
};
use super::solidity::{
    active_ctx, gen_expr_test, has_non_identity_init_params, is_mapping_type,
    reset_active_ctx, reset_active_scratch, set_active_ctx, sol_type_entity, EvmCtx,
};
use super::solidity::core::types::{
    sol_field_ident, sol_sanitize_ident,
};
use crate::ast::*;
use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::process::Command;


/// A contract deployed by a `deploy <binding> = <Entity>(...)` step, held
/// for the rest of the enclosing test body so that `call <binding>.route(...)`
/// resolves to the right entity and the right Solidity local.
struct Peer<'a> {
    entity: &'a Entity,
    /// The typed Solidity local (`_peer_asset`), used to make calls.
    var: String,
}

/// Bindings visible at a given point in one test body.
type PeerMap<'a> = std::collections::HashMap<String, Peer<'a>>;

/// Drop `address <b> = address(_peer_<b>);` lines for bindings nothing else
/// mentions.
///
/// A peer is worth binding to a name so it can be *passed* somewhere
/// (`call t0.transfer(pair, 400)`); plenty of tests only ever call on the
/// peer and never pass it, and for those Solidity warns about an unused
/// local. Deciding this up front would mean walking every expression shape
/// in the remaining steps; deciding it here needs only the text that was
/// actually emitted, and the text is the thing the warning is about.
/// Close the Solidity block of a `call` step: its argument temporaries, the
/// call's `_ret_*` / `_cam_init_arg_*` locals and the assertions that read
/// them end there, so a test of many steps does not keep every step's values
/// live to the end of the function ("stack too deep" without via-IR). The
/// step's text starts at `mark`; `let`s and deploy handles, which later steps
/// read, are separate steps and stay outside.
fn close_step_scope(out: &mut String, mark: &mut Option<usize>) {
    let Some(m) = mark.take() else { return };
    let inner = out.split_off(m);
    if inner.trim().is_empty() {
        out.push_str(&inner);
        return;
    }
    out.push_str("        {\n");
    for line in inner.lines() {
        if !line.is_empty() {
            out.push_str("    ");
            out.push_str(line);
        }
        out.push('\n');
    }
    out.push_str("        }\n");
}

fn drop_unused_peer_addresses(body: &str, bindings: &[String]) -> String {
    let mut out = body.to_string();
    for b in bindings {
        let decl = format!("        address {} = address(_peer_{});\n", b, b);
        if !out.contains(&decl) {
            continue;
        }
        let without = out.replace(&decl, "");
        // Word-boundary count, so `pair` is not found inside `_peer_pair`.
        let mentioned = without
            .match_indices(b.as_str())
            .any(|(i, _)| {
                let before = without[..i].chars().next_back();
                let after = without[i + b.len()..].chars().next();
                !before.is_some_and(is_ident_char) && !after.is_some_and(is_ident_char)
            });
        if !mentioned {
            out = without;
        }
    }
    out
}

/// Emit a `deploy <binding> = <Entity>(args) with { ... }` step.
///
/// Two locals come out of this: the typed one that calls are made through,
/// and an `address` under the binding's own name so the binding can be
/// passed as an argument (`call constructor(asset)`), which is the whole
/// point of deploying a peer in the first place.
thread_local! {
    /// While a test contract is generated: the peer handles its bodies deploy,
    /// declared as contract fields (`(entity, name)`).
    static PEER_FIELDS: std::cell::RefCell<Option<Vec<(String, String)>>> = const { std::cell::RefCell::new(None) };
}

thread_local! {
    /// The address checks of the test function being generated (plan
    /// `lean-scenario-address-distinctness`): the scenario's address literals
    /// and the instances checked so far, `(entity, predict call)`.
    static ADDRESS_CHECKS: std::cell::RefCell<Option<(Vec<cambrian_core::U256>, Vec<(String, String)>)>> =
        const { std::cell::RefCell::new(None) };
}

/// The address checks of one test function; dropping it ends them.
struct AddressChecksGuard;

impl AddressChecksGuard {
    /// Starts the checks when the test deploys through the factory (its
    /// predictions are what Lean's `Entity.address` denotes). Call after
    /// [`SpecActiveGuard::begin`]: the literals are the active spec's.
    fn begin(entity: &str, factory: bool) -> Self {
        let literals = factory.then(|| {
            SPEC_FRAME.with(|f| {
                let f = f.borrow();
                let owner = f.active.as_ref().map(|a| a.owner.clone());
                owner
                    .and_then(|o| f.specs.get(&o))
                    .map(|specs| {
                        crate::analysis::scenario_addresses::address_literals(
                            specs.iter().filter(|s| s.subject.as_deref().is_none_or(|e| e == entity)),
                        )
                    })
                    .unwrap_or_default()
            })
        });
        ADDRESS_CHECKS.with(|c| *c.borrow_mut() = literals.map(|l| (l, Vec::new())));
        AddressChecksGuard
    }
}

impl Drop for AddressChecksGuard {
    fn drop(&mut self) {
        ADDRESS_CHECKS.with(|c| *c.borrow_mut() = None);
    }
}

/// The Foundry side of the Lean statement's address premises for an instance
/// of `entity` with these identity arguments: its predicted CREATE2 address
/// differs from every address literal of the scenario and from the instances
/// of other entities checked before it. A failure means a Lean premise is
/// false on EVM, so the Lean theorem for this scenario may be vacuous.
/// Same-entity pairs and zero are not checked: only a keccak collision can
/// make those premises false.
fn emit_address_checks(entity: &str, identity_args: &[String], out: &mut String) {
    ADDRESS_CHECKS.with(|c| {
        let mut c = c.borrow_mut();
        let Some((literals, seen)) = c.as_mut() else { return };
        let predict = format_factory_predict_call(entity, identity_args);
        if seen.iter().any(|(e, p)| e == entity && *p == predict) {
            return;
        }
        for v in literals.iter() {
            let v = v.to_display_decimal();
            out.push_str(&format!(
                "        assertTrue({predict} != address(uint160({v})), \"address premise: {entity} vs {v}\");\n"
            ));
        }
        for (e, p) in seen.iter().filter(|(e, _)| e != entity) {
            out.push_str(&format!("        assertTrue({predict} != {p}, \"address premise: {entity} vs {e}\");\n"));
        }
        seen.push((entity.to_owned(), predict));
    });
}

fn gen_deploy_peer<'a>(
    peer_entity: &'a Entity,
    binding: &str,
    args: &[Expr],
    init_state: &[(String, Expr)],
    program: &Program,
    peers: &mut PeerMap<'a>,
    restore_prank_sender: Option<&str>,
    expected_throw: Option<&Revert>,
    step_index: usize,
    let_types: &HashMap<String, String>,
    value: Option<&str>,
    out: &mut String,
) {
    // The Lean premises of this instance's identity, before the prank
    // sandwich (a prank does not change what a `predict*` view returns).
    let identity_args: Vec<String> = peer_entity
        .members
        .iter()
        .filter(|m| m.is_identity)
        .map(|m| {
            init_state
                .iter()
                .find(|(field, _)| field == &m.name)
                .map(|(_, value)| gen_expr_test_typed(value, peer_entity, &m.ty, None))
                .unwrap_or_else(|| default_value_for_type(&m.ty))
        })
        .collect();
    emit_address_checks(&peer_entity.name, &identity_args, out);
    // Q12-A: factory `deploy*` must run as the test contract (owner), not the
    // pranked `msg.sender` used for subsequent `call` steps. A `sys { origin }`
    // in force is still the transaction's origin.
    out.push_str("        vm.stopPrank();\n");
    if TEST_ORIGIN.with(|o| o.borrow().is_some()) {
        out.push_str(&start_prank_stmt("address(this)"));
    }
    let addr_local = sol_sanitize_ident(binding);
    // In a test contract the handle is a contract field (no stack slot for the
    // rest of the body); a name another test gives a different entity gets a
    // suffix.
    let peer_var = PEER_FIELDS.with(|f| {
        let mut f = f.borrow_mut();
        let Some(fields) = f.as_mut() else { return format!("_peer_{}", addr_local) };
        let base = format!("_peer_{}", addr_local);
        let mut name = base.clone();
        let mut n = 2;
        loop {
            match fields.iter().find(|(_, existing)| *existing == name) {
                Some((ty, _)) if *ty == peer_entity.name => break,
                Some(_) => {
                    name = format!("{base}_{n}");
                    n += 1;
                }
                None => {
                    fields.push((peer_entity.name.clone(), name.clone()));
                    break;
                }
            }
        }
        name
    });
    let as_field = PEER_FIELDS.with(|f| f.borrow().is_some());

    // Identity members are CREATE2 salt ingredients: the real factory fixes
    // them at deploy time and no setter exists, so a `with { }` entry naming
    // one has to become a constructor argument rather than a storage poke.
    // Anything not named in the clause keeps the type's default, matching
    // what `setUp()` does for the entity under test.
    let identity_members: Vec<&Member> =
        peer_entity.members.iter().filter(|m| m.is_identity).collect();
    let identity_arg = |m: &Member| -> String {
        init_state
            .iter()
            .find(|(field, _)| field == &m.name)
            .map(|(_, value)| gen_expr_test_typed(value, peer_entity, &m.ty, None))
            .unwrap_or_else(|| default_value_for_type(&m.ty))
    };

    let mut deploy_args: Vec<String> = identity_members.iter().map(|m| identity_arg(m)).collect();
    if !args.is_empty() {
        deploy_args.extend(init_route_arg_exprs_sol(peer_entity, args));
    } else {
        deploy_args.extend(init_route_ctor_arg_defaults(peer_entity));
    }
    let types = deployment_argument_types(peer_entity);
    let deploy_args = prepare_expected_revert(
        program, peer_entity, &types, &deploy_args, expected_throw, step_index, let_types, out);
    // `msg { value: V }` before the deploy is the deploy's value; the test
    // contract pays it.
    if let Some(v) = value {
        out.push_str(&format!("        if (address(this).balance < {v}) vm.deal(address(this), {v});\n"));
    }
    let payable = super::solidity::active_ctx().allow_constructor_payable;
    super::evm_harness_factory::emit_factory_deploy_valued(
        &peer_entity.name,
        (!as_field).then_some(peer_entity.name.as_str()),
        &peer_var,
        &deploy_args,
        value,
        payable,
        out,
    );
    out.push_str(&format!(
        "        address {} = address({});\n",
        addr_local, peer_var
    ));

    // Non-identity seeds are ordinary storage, written the same way a
    // test-level `with { ... }` writes them.
    let storage_seeds: Vec<(String, Expr)> = init_state.iter()
        .filter(|(field, _)| !identity_members.iter().any(|m| &m.name == field))
        .cloned()
        .collect();
    if !storage_seeds.is_empty() {
        gen_state_init(peer_entity, &storage_seeds, &peer_var, program, out);
        // `gen_state_init` leaves map literals to the map seeder.
        gen_mapping_pin_init(peer_entity, &storage_seeds, &peer_var, program, let_types, out);
    }

    if let Some(sender) = restore_prank_sender {
        out.push_str(&start_prank_stmt(sender));
    }

    peers.insert(binding.to_string(), Peer { entity: peer_entity, var: peer_var });
}

/// Expectations that follow a `deploy` step. `expect state` and predicates
/// stay bound to the entity under test (the deployed instance when the host
/// itself was deployed); a deploy has no return value, so `expect return`
/// after it is rejected by the validator (T5).
fn gen_post_deploy_assertions(
    assertions: &[PostCallAssert],
    _program: &Program,
    entity: &Entity,
    subject_var: &str,
    test_name: &str,
    _ret_n: u32,
    let_types: &HashMap<String, String>,
    out: &mut String,
) {
    for a in assertions {
        match a {
            PostCallAssert::State(fields) => {
                gen_expect_state(entity, fields, subject_var, test_name, Some(let_types), out);
            }
            PostCallAssert::Effects(_) => unreachable!("X02 refuses `expect effects` after a `deploy` step"),
            PostCallAssert::Pred(cond) => {
                gen_expect_pred(cond, test_name, out);
            }
            PostCallAssert::Throw(_)
            | PostCallAssert::Return(_)
            | PostCallAssert::ReturnTuple(_)
            | PostCallAssert::ReturnLens(..) => {}
        }
    }
}

/// Per test/fuzz-function counter for `_ret_<n>` Solidity locals.
// ---------------------------------------------------------------------------
// Specification expressions through the checked harness frame (P11b-6e-3b)
// ---------------------------------------------------------------------------

/// The checked specifications of the program being generated, by owner
/// (`test "name"`), and the frame of the `test` / `fuzz` body being printed.
#[derive(Default)]
struct SpecFrameState {
    /// By owner; two entities may declare specifications of the same name,
    /// and expression ids tell them apart.
    specs: HashMap<String, Vec<crate::ir::checked::CheckedSpec>>,
    total_fns: HashSet<crate::ir::checked::PureFnRef>,
    /// Entity constants by `(entity, name)`: the test contract declares its
    /// own copy of the subject's constants.
    constants: HashMap<(String, String), crate::ir::checked::TExpr>,
    /// Expressions the harness already evaluated into a Solidity local.
    locals: HashMap<crate::ast::ExprId, String>,
    active: Option<ActiveSpec>,
}

struct ActiveSpec {
    owner: String,
    entity: String,
    names: HashMap<String, Vec<String>>,
    subject: String,
    instances: HashMap<String, String>,
    /// The invariant handler (`_handler` in the test contract, `""` for the
    /// handler's own functions); `None` outside invariants.
    handler: Option<String>,
    /// `msg.sender` of an invariant position (the handler's caller).
    sender: Option<String>,
    /// The next free evaluation-order temporary of the test or fuzz function
    /// being printed: its hosted positions share one Solidity scope.
    tmp: std::cell::Cell<usize>,
}

thread_local! {
    static SPEC_FRAME: std::cell::RefCell<SpecFrameState> = std::cell::RefCell::new(SpecFrameState::default());
}

/// Installs the program's checked specifications for one test-file generation.
struct SpecFrameGuard;

impl SpecFrameGuard {
    fn install(program: &Program) -> Self {
        let specs = crate::ir::checked::check_specs(program, crate::target::Domain::Evm);
        let typed = crate::ir::checked::check_program(program, crate::target::Domain::Evm);
        SPEC_FRAME.with(|f| {
            *f.borrow_mut() = SpecFrameState {
                specs: specs.specs.into_iter().fold(HashMap::new(), |mut m, s| {
                    m.entry(s.owner.clone()).or_insert_with(Vec::new).push(s);
                    m
                }),
                total_fns: typed.total_fns,
                constants: typed
                    .constants
                    .into_iter()
                    .filter_map(|c| match c.owner {
                        crate::ir::ty::DeclarationScope::Entity(e) => Some(((e, c.name), c.value)),
                        _ => None,
                    })
                    .collect(),
                locals: HashMap::new(),
                active: None,
            }
        });
        SpecFrameGuard
    }
}

impl Drop for SpecFrameGuard {
    fn drop(&mut self) {
        SPEC_FRAME.with(|f| *f.borrow_mut() = SpecFrameState::default());
    }
}

/// The Solidity name of a test, fuzz or invariant local (a `let`, a fuzz or
/// action parameter): its source name, with a Solidity reserved word escaped
/// the way route parameters are, and kept apart from the locals the harness
/// itself declares ([`HARNESS_LOCAL_PREFIXES`]).
pub(crate) fn test_local(name: &str) -> String {
    // Escaping prefixes `_`, so a source name that is already underscores and
    // then an escaped word (`_calldata`) takes one more `_`: `calldata` and
    // `_calldata` stay apart in one handler parameter list.
    let bare = name.trim_start_matches('_');
    if bare.len() < name.len() {
        // Harness locals start with one or two underscores; two more keep
        // `_ret_1` and `__ret_1` apart from them and from each other.
        if HARNESS_LOCAL_PREFIXES.iter().any(|p| bare.starts_with(p)) {
            return format!("__{name}");
        }
        if sol_sanitize_ident(bare) != bare {
            return format!("_{name}");
        }
    }
    sol_sanitize_ident(name)
}

/// What follows the leading underscores of a local the Foundry harness
/// declares in a test or handler function: `_ret_1`, `__cam_mask`, `_eff0_n`.
const HARNESS_LOCAL_PREFIXES: &[&str] = &["ret_", "cam_", "cbr_", "eff", "fa_", "peer_", "st_"];

/// The body of `owner` being printed: its fuzz parameters and body `let`s keep
/// their source names as Solidity locals (see [`test_local`]).
struct SpecActiveGuard;

impl SpecActiveGuard {
    fn begin(owner: String, entity: &str, subject: &str, params: &[Param], body: &[TestStep]) -> Self {
        SPEC_FRAME.with(|f| {
            let mut f = f.borrow_mut();
            // A new Solidity function: locals hosted in another (a property's
            // pinned test and its fuzz share expression ids) are out of scope.
            f.locals.clear();
            let lets = body.iter().filter_map(|s| match s {
                TestStep::Let { name, .. } => Some(name),
                _ => None,
            });
            let names = params
                .iter()
                .map(|p| &p.name)
                .chain(lets)
                .map(|n| (n.clone(), vec![test_local(n)]))
                .collect();
            f.active = f.specs.contains_key(&owner).then(|| ActiveSpec {
                owner,
                entity: entity.to_owned(),
                names,
                subject: subject.to_owned(),
                instances: HashMap::new(),
                handler: None,
                sender: None,
                tmp: std::cell::Cell::new(0),
            });
        });
        SpecActiveGuard
    }

    /// One region of an invariant file (the handler contract or the test
    /// contract): `names` are the harness names of the invariant's bindings
    /// there, `handler` how it reaches the `derived` queries.
    fn begin_invariant(
        inv: &InvariantDecl,
        entity: &str,
        subject: &str,
        instances: HashMap<String, String>,
        names: HashMap<String, Vec<String>>,
        handler: &str,
    ) -> Self {
        SPEC_FRAME.with(|f| {
            let mut f = f.borrow_mut();
            let owner = invariant_owner(inv);
            f.active = f.specs.contains_key(&owner).then(|| ActiveSpec {
                owner,
                entity: entity.to_owned(),
                names,
                subject: subject.to_owned(),
                instances,
                handler: Some(handler.to_owned()),
                sender: Some("msg.sender".to_owned()),
                tmp: std::cell::Cell::new(0),
            });
        });
        SpecActiveGuard
    }
}

/// The harness names of an invariant's bindings in one region: instances as
/// their contract addresses, `track` bindings as `track(name)`, action / query
/// parameters and query `let`s under their own names.
fn invariant_frame_names(
    inv: &InvariantDecl,
    instance_var: &dyn Fn(&str) -> String,
    track: &dyn Fn(&str) -> String,
) -> HashMap<String, Vec<String>> {
    let mut names: HashMap<String, Vec<String>> = HashMap::new();
    for inst in &inv.instances {
        names.insert(inst.name.clone(), vec![format!("address({})", instance_var(&inst.name))]);
    }
    for b in &inv.track {
        names.insert(b.name.clone(), vec![track(&b.name)]);
    }
    let own = inv
        .actions
        .iter()
        .flat_map(|a| a.params.iter().map(|p| &p.name).chain(step_lets(&a.body)))
        .chain(inv.derived.iter().flat_map(|q| q.params.iter().map(|p| &p.name).chain(step_lets(&q.body))));
    for n in own {
        names.insert(n.clone(), vec![test_local(n)]);
    }
    names
}

fn step_lets(body: &[TestStep]) -> impl Iterator<Item = &String> {
    body.iter().filter_map(|s| match s {
        TestStep::Let { name, .. } => Some(name),
        _ => None,
    })
}

impl Drop for SpecActiveGuard {
    fn drop(&mut self) {
        SPEC_FRAME.with(|f| f.borrow_mut().active = None);
    }
}

fn spec_frame_update(update: impl FnOnce(&mut ActiveSpec)) {
    SPEC_FRAME.with(|f| {
        if let Some(a) = f.borrow_mut().active.as_mut() {
            update(a);
        }
    });
}

/// `expr` printed through the checked harness frame, when it is a checked
/// position of the body being printed; `None` leaves it to the legacy printer.
/// An expression standing for the Solidity local `name` the harness has
/// already assigned (`_cam_init_arg_*`, a `forall` start value).
fn harness_local(name: String) -> Expr {
    let e = Expr::new(ExprKind::Ident(name.clone()));
    SPEC_FRAME.with(|f| f.borrow_mut().locals.insert(e.id, name));
    e
}

/// A specification position printed through the frame; the panic is a
/// validation bug (X01 / Y refuse what the frame cannot print).
#[track_caller]
pub(crate) fn spec_print(expr: &Expr) -> String {
    spec_frame_print(expr).unwrap_or_else(|| {
        panic!(
            "test contract: no checked lowering for {:?} at {}; validation should have refused it (X01)",
            expr.kind,
            std::panic::Location::caller()
        )
    })
}

/// A specification position in a step that hosts statements (an `expect`
/// predicate, a `let` value; see `spec_hosts_statements`): the
/// evaluation-order temporaries its value needs go to `out` right before the
/// line the caller writes next.
#[track_caller]
fn spec_print_hosted(expr: &Expr, out: &mut String) -> String {
    let (lines, v) = spec_frame_print_lines_in(expr, true).unwrap_or_else(|| {
        panic!(
            "test contract: no checked lowering for {:?} at {}; validation should have refused it (X01)",
            expr.kind,
            std::panic::Location::caller()
        )
    });
    for l in lines {
        out.push_str(&format!("        {l}\n"));
    }
    v
}

/// Pre-host `expr` (a value printed later by a printer without `out`): the
/// evaluation-order temporaries it needs go to `out` now, and later prints of
/// the same expression read the value they computed.
fn prehost(expr: &Expr, out: &mut String) {
    let Some((lines, v)) = spec_frame_print_lines_in(expr, true) else { return };
    if lines.is_empty() {
        return;
    }
    for l in lines {
        out.push_str(&format!("        {l}\n"));
    }
    SPEC_FRAME.with(|f| f.borrow_mut().locals.insert(expr.id, v));
}

/// The expressions of `step` that are evaluated before the step's own
/// statement (call and deploy arguments, deploy pins, an `expect emit`'s
/// arguments, which Foundry needs before the call): hosted at the step.
fn step_pre_exprs(step: &TestStep) -> Vec<&Expr> {
    match step {
        TestStep::Call { args, .. } => args.iter().collect(),
        TestStep::DeployPeer { args, init_state, .. } => args.iter().chain(init_state.iter().map(|(_, v)| v)).collect(),
        TestStep::ExpectEmit { args, .. } => args.iter().collect(),
        _ => Vec::new(),
    }
}

/// The values a post-call assertion compares against, hosted right before
/// the assertion (after the call).
fn post_call_exprs(step: &TestStep) -> Vec<&Expr> {
    match step {
        TestStep::ExpectReturn { value } | TestStep::ExpectReturnLens { value, .. } => vec![value],
        TestStep::ExpectReturnTuple { values } => values.iter().collect(),
        TestStep::ExpectState { fields } => fields.iter().map(|(_, v)| v).collect(),
        _ => Vec::new(),
    }
}

/// The test-step positions that host evaluation-order statements: an
/// `expect` predicate and a `let` value print through `spec_print_hosted`
/// right before the line that uses them.
pub(crate) fn spec_hosting_positions(program: &Program) -> HashSet<crate::ast::ExprId> {
    let mut ids = HashSet::new();
    let bodies = program
        .tests
        .iter()
        .map(|t| &t.body)
        .chain(program.fuzz_tests.iter().map(|f| &f.body))
        .chain(program.properties.iter().flat_map(|p| std::iter::once(&p.body).chain(p.instances.iter().map(|i| &i.body_delta))));
    for body in bodies {
        for step in body {
            match step {
                TestStep::Let { value, .. } => {
                    ids.insert(value.id);
                }
                TestStep::ExpectPred { cond } | TestStep::Assume { cond } => {
                    ids.insert(cond.id);
                }
                // An effect pattern's destination and message operands print
                // their statements inside the observation block
                // (`gen_effect_observation`).
                TestStep::ExpectEffects { elements } => {
                    for element in elements {
                        match element {
                            TestEffectElement::Effect(TestEffect::Send { args, dest, .. }) => {
                                ids.insert(dest.id);
                                ids.extend(args.iter().map(|a| a.id));
                            }
                            TestEffectElement::Effect(TestEffect::Deploy { args, .. }) => {
                                ids.extend(args.iter().map(|a| a.id));
                            }
                            _ => {}
                        }
                    }
                }
                _ => {}
            }
            ids.extend(step_pre_exprs(step).into_iter().map(|e| e.id));
            ids.extend(post_call_exprs(step).into_iter().map(|e| e.id));
        }
    }
    // Pins are seeded by statements too (`gen_state_init`).
    let pins = program
        .tests
        .iter()
        .map(|t| &t.init_state)
        .chain(program.fuzz_tests.iter().map(|f| &f.init_state))
        .chain(program.properties.iter().flat_map(|p| std::iter::once(&p.init_state).chain(p.instances.iter().map(|i| &i.init_state))));
    for pin in pins {
        ids.extend(pin.iter().map(|(_, v)| v.id));
    }
    ids
}

/// The source text a `let` stands for in later legacy positions: its value,
/// or its Solidity local when the value needs statements (printed once, by
/// `gen_let_binding`).
fn let_text(name: &str, value: &Expr) -> String {
    spec_frame_print_lines(value)
        .map(|(lines, v)| if lines.is_empty() { v } else { name.to_owned() })
        .unwrap_or_else(|| spec_print(value))
}

/// A position outside the steps that host statements: validation refuses (X01)
/// a value there that needs evaluation-order temporaries (`spec_needs_statements`).
pub(crate) fn spec_frame_print(expr: &Expr) -> Option<String> {
    spec_frame_print_lines(expr).and_then(|(lines, out)| lines.is_empty().then_some(out))
}

/// [`spec_frame_print`] with the statements the value needs before it, for
/// positions that can host them (an invariant `check` function body).
pub(crate) fn spec_frame_print_lines(expr: &Expr) -> Option<(Vec<String>, String)> {
    spec_frame_print_lines_in(expr, false)
}

/// [`spec_frame_print_lines`]; `hosted` when the statements go into the test
/// or fuzz function being printed, so the next position numbers its
/// temporaries after these.
fn spec_frame_print_lines_in(expr: &Expr, hosted: bool) -> Option<(Vec<String>, String)> {
    SPEC_FRAME.with(|f| {
        let f = f.borrow();
        if let Some(local) = f.locals.get(&expr.id) {
            return Some((Vec::new(), local.clone()));
        }
        let active = f.active.as_ref()?;
        let (spec, e) = f.specs.get(&active.owner)?.iter().find_map(|s| Some((s, s.expr(expr.id)?)))?;
        let (lines, v, next) = frame_print_texpr(&f, active, spec, e)?;
        if hosted {
            active.tmp.set(next);
        }
        Some((lines, v))
    })
}

/// The key `key` (source text) of the map-literal pin `map`, printed through
/// the frame.
fn spec_frame_print_map_key(map: &Expr, key: &str) -> Option<String> {
    SPEC_FRAME.with(|f| {
        let f = f.borrow();
        let active = f.active.as_ref()?;
        let (spec, e) = f.specs.get(&active.owner)?.iter().find_map(|s| Some((s, s.map_keys.get(&(map.id, key.to_owned()))?)))?;
        let (lines, v, _) = frame_print_texpr(&f, active, spec, e)?;
        lines.is_empty().then_some(v)
    })
}

fn frame_print_texpr(
    f: &SpecFrameState,
    active: &ActiveSpec,
    spec: &crate::ir::checked::CheckedSpec,
    e: &crate::ir::checked::TExpr,
) -> Option<(Vec<String>, String, usize)> {
    {
        super::solidity::core::checked::spec_printable(e).ok()?;
        let (sender, subject_address) = match &active.sender {
            Some(s) => (s.clone(), format!("address({})", active.subject)),
            None => super::solidity::core::expr::current_test_call_context()
                .map(|c| (c.sender, c.subject))
                .unwrap_or_else(|| ("address(this)".into(), format!("address({})", active.subject))),
        };
        let frame = super::solidity::core::checked::HarnessFrame {
            entity: active.entity.clone(),
            subject: active.subject.clone(),
            instances: active.instances.clone(),
            msg_sender: sender,
            sys_address: subject_address,
            sys_origin: TEST_ORIGIN.with(|o| o.borrow().clone()),
            handler: active.handler.clone(),
        };
        let ctx = super::solidity::active_ctx();
        let printed = super::solidity::core::scratch::with_active_scratch(|scratch| {
            super::solidity::core::checked::print_spec_expr_from(
                e,
                &spec.bindings,
                &active.names,
                &frame,
                &f.total_fns,
                &ctx,
                scratch,
                active.tmp.get(),
            )
        });
        Some(printed)
    }
}

struct RetCounter(u32);

impl RetCounter {
    fn new() -> Self {
        Self(0)
    }

    fn bump(&mut self) -> u32 {
        self.0 += 1;
        self.0
    }

    fn current(&self) -> u32 {
        self.0
    }
}

pub(crate) fn find_init_route<'a>(entity: &'a Entity) -> Option<&'a Route> {
    entity
        .routes
        .iter()
        .find(|r| r.is_init || r.name == "constructor")
}

/// `call constructor(...)` or `call <init-route>(...)` in a lowered test body.
pub(crate) fn is_init_route_call(entity: &Entity, route: &str) -> bool {
    if route == "constructor" {
        return true;
    }
    find_init_route(entity).is_some_and(|r| r.name == route)
}

/// Any init-route `call` whose nearest post-call assertions include `expect throw`.
fn init_route_call_expects_throw(entity: &Entity, steps: &[TestStep]) -> bool {
    steps.iter().enumerate().any(|(i, step)| {
        matches!(step, TestStep::Call { route, .. } if is_init_route_call(entity, route))
            && collect_post_call_assertions(steps, i + 1)
                .iter()
                .any(|a| matches!(a, PostCallAssert::Throw(_)))
    })
}

/// True when any generated `test` / `fuzz` body calls the entity init route for a
/// successful deploy (per-test `factory.deploy*` in the body, not `setUp`).
/// True when any test/fuzz deploys the host entity via `deploy binding = Host(...)`.
fn suite_deploys_host_via_peer(
    host: &Entity,
    tests: &[&TestDecl],
    fuzzes: &[&FuzzDecl],
) -> bool {
    let steps_deploy_host = |steps: &[TestStep]| {
        steps.iter().any(|step| {
            matches!(
                step,
                TestStep::DeployPeer {
                    entity: peer_name,
                    ..
                } if peer_name == &host.name
            )
        })
    };
    tests
        .iter()
        .any(|t| steps_deploy_host(&t.body))
        || fuzzes.iter().any(|f| steps_deploy_host(&f.body))
}

/// Whether a body needs the default instance of the entity under test: it
/// does not construct the host itself, or it seeds / calls the default
/// instance before its first `deploy` of the host.
fn body_uses_default_instance(host: &Entity, steps: &[TestStep], seeds_state: bool) -> bool {
    if steps.iter().any(|s| {
        matches!(s, TestStep::Call { route, .. } if is_init_route_call(host, route))
    }) {
        return false;
    }
    let first_host_deploy = steps.iter().position(|s| {
        matches!(s, TestStep::DeployPeer { entity, .. } if entity == &host.name)
    });
    match first_host_deploy {
        None => true,
        Some(at) => {
            seeds_state
                || steps[..at]
                    .iter()
                    .any(|s| matches!(s, TestStep::Call { target: None, .. }))
        }
    }
}

/// Identity pins are constructor arguments, not storage seeds.
fn pins_seed_storage(entity: &Entity, pins: &[(String, Expr)]) -> bool {
    pins.iter().any(|(name, _)| {
        !entity.members.iter().any(|m| m.is_identity && &m.name == name)
    })
}

fn suite_deploys_via_constructor(
    entity: &Entity,
    tests: &[&TestDecl],
    fuzzes: &[&FuzzDecl],
) -> bool {
    // A body that calls the init route, even one expected to throw, never
    // uses the default instance: `setUp` deploying one with default arguments
    // could itself be refused (a guard on the arguments). The other bodies
    // deploy their own (`body_uses_default_instance`).
    fn body_calls_init_for_deploy(entity: &Entity, steps: &[TestStep]) -> bool {
        steps.iter().any(|step| matches!(step, TestStep::Call { route, .. } if is_init_route_call(entity, route)))
    }
    tests
        .iter()
        .any(|t| body_calls_init_for_deploy(entity, &t.body))
        || fuzzes.iter().any(|f| body_calls_init_for_deploy(entity, &f.body))
}

/// Foundry invariant handler wrapper name for a route. Solidity reserves
/// `constructor` for contract creation, so init routes are prefixed.
pub(crate) fn invariant_handler_action_fn(entity: &Entity, route: &str) -> String {
    if is_init_route_call(entity, route) {
        format!("cam_init_{}", route)
    } else {
        sol_sanitize_ident(route)
    }
}

/// What a route call does when the callee reverts.
#[derive(Clone, Copy)]
enum OnRevert {
    /// The revert propagates (test steps, `fail_on_revert` handlers).
    Bubble,
    /// The handler action ends without counting the call.
    Return,
    /// The same, for an invariant that reads `trace::length`: the step was
    /// taken, so its length counts it.
    ReturnTaken,
}

/// `receive` and `fallback` have no selector: a test reaches them with a
/// low-level call, `receive` with empty calldata and `fallback` with one
/// zero byte (no selector matches it).
fn special_entry_calldata(route: &str) -> Option<&'static str> {
    match route {
        "receive" => Some("hex\"\""),
        "fallback" => Some("hex\"00\""),
        _ => None,
    }
}

/// The statement that calls `route` on `target` from a test or a handler.
fn route_call_stmt(target: &str, route: &str, value_modifier: &str, args: &str, on_revert: OnRevert) -> String {
    let Some(calldata) = special_entry_calldata(route) else {
        let call = format_solidity_route_call(target, route, value_modifier, args);
        return match on_revert {
            OnRevert::Bubble => format!("        {call};\n"),
            OnRevert::Return => format!("        try {call} {{}} catch {{ return; }}\n"),
            OnRevert::ReturnTaken => format!("        try {call} {{}} catch {{ _traceLen++; return; }}\n"),
        };
    };
    match on_revert {
        OnRevert::Bubble => format!(
            "        {{\n            (bool __cbr_ok, bytes memory __cbr_data) = address({target}).call{value_modifier}({calldata});\n            if (!__cbr_ok) {{ assembly (\"memory-safe\") {{ revert(add(__cbr_data, 32), mload(__cbr_data)) }} }}\n        }}\n"
        ),
        OnRevert::Return => format!(
            "        {{\n            (bool __cbr_ok, ) = address({target}).call{value_modifier}({calldata});\n            if (!__cbr_ok) return;\n        }}\n"
        ),
        OnRevert::ReturnTaken => format!(
            "        {{\n            (bool __cbr_ok, ) = address({target}).call{value_modifier}({calldata});\n            if (!__cbr_ok) {{ _traceLen++; return; }}\n        }}\n"
        ),
    }
}

/// Dummy holder used when an address init-route slot has no `senders { ... }`
/// and no handler yet. Matches RehearsalToken's first sender (`0xa01`).
pub(crate) const DUMMY_HOLDER_SOL: &str =
    "address(uint160(uint256(0x0000000000000000000000000000000000000000000000000000000000000a01)))";

/// How to fill one init-route / `initialize` parameter from `init { ... }`.
pub(crate) enum InitRouteArg<'a> {
    Expr(&'a Expr),
    DummyHolder,
    /// Foundry `address(_handler)`.
    Handler,
    /// Multi-entity sibling instance (`address(_tok)` / `_addr_tok`).
    SiblingInstance(&'a str),
    Default,
}

/// Inputs for resolving init-route / `initialize` arguments.
#[derive(Clone, Copy)]
pub(crate) struct InitRouteFill<'a> {
    pub entity: &'a Entity,
    pub explicit_args: Option<&'a [Expr]>,
    pub init_state: &'a [(String, Expr)],
    pub deploy: &'a [Expr],
    pub senders: &'a [Expr],
    /// Fill unmatched address slots with dummy `0xa01` (or senders, unary).
    pub dummy_unmatched_address: bool,
    /// Fill unmatched address slots with the invariant handler / tester sender.
    pub handler_unmatched_address: bool,
    /// `(instance_name, entity_name)` available in this invariant.
    pub siblings: &'a [(&'a str, &'a str)],
}

impl<'a> InitRouteFill<'a> {
    pub(crate) fn unit_defaults(entity: &'a Entity) -> Self {
        Self {
            entity,
            explicit_args: None,
            init_state: &[],
            deploy: &[],
            senders: &[],
            dummy_unmatched_address: false,
            handler_unmatched_address: false,
            siblings: &[],
        }
    }
}

/// Multi-entity factory deploy loop: tracks which instances are already on-chain
/// so forward sibling refs use `predict*` instead of `address(0)` (U4-4c Step 1c).
pub(crate) struct MultiFactoryDeployCtx<'a> {
    pub entity_for_inst: &'a [(&'a str, &'a Entity)],
    pub inits: &'a [&'a [(String, Expr)]],
    pub siblings: &'a [(&'a str, &'a str)],
    pub deployed: std::collections::HashSet<String>,
}

impl<'a> MultiFactoryDeployCtx<'a> {
    fn sibling_entity(&self, inst: &str) -> Option<&'a Entity> {
        self.entity_for_inst
            .iter()
            .find(|(n, _)| *n == inst)
            .map(|(_, e)| *e)
    }

    fn sibling_init(&self, inst: &str) -> &'a [(String, Expr)] {
        self.entity_for_inst
            .iter()
            .zip(self.inits.iter())
            .find(|((n, _), _)| *n == inst)
            .map(|(_, init)| *init)
            .unwrap_or(&[])
    }

    fn sibling_instance_ref_sol(&self, inst: &str) -> String {
        if self.deployed.contains(inst) {
            return format!("address(_{inst})");
        }
        let entity = self
            .sibling_entity(inst)
            .unwrap_or_else(|| panic!("unknown sibling instance '{inst}'"));
        let init = self.sibling_init(inst);
        let predict_args = identity_ctor_args_sol(entity, init, self.siblings, Some(self));
        format!(
            "address({})",
            format_factory_predict_call(&entity.name, &predict_args)
        )
    }
}

fn pattern_ident(pat: &Pattern) -> Option<&str> {
    match pat {
        Pattern::Ident(s) => Some(s.as_str()),
        Pattern::Deref(inner) => pattern_ident(inner),
        _ => None,
    }
}

/// True when `expr` mentions a bare identifier (used to detect `in ctor(x) => x`).
fn expr_mentions_ident(expr: &Expr, name: &str) -> bool {
    expr_any(expr, &|e| matches!(&e.kind, ExprKind::Ident(s) if s == name))
}

/// True when `expr` reads `msg::*` / `sys::*`, whose test value depends on
/// the step's call context.
fn expr_reads_call_context(expr: &Expr) -> bool {
    expr_any(expr, &|e| matches!(e.kind, ExprKind::MsgField(_) | ExprKind::SysField(_)))
}

fn expr_any(expr: &Expr, p: &dyn Fn(&Expr) -> bool) -> bool {
    if p(expr) {
        return true;
    }
    match &expr.kind {
        ExprKind::BinOp(l, _, r) | ExprKind::Index(l, r) | ExprKind::Range(l, r) | ExprKind::Let(_, l, r) => {
            expr_any(l, p) || expr_any(r, p)
        }
        ExprKind::UnaryOp(_, e)
        | ExprKind::Some(e)
        | ExprKind::Cast(e, _)
        | ExprKind::FieldAccess(e, _)
        | ExprKind::Closure(_, e) => expr_any(e, p),
        ExprKind::MethodCall(recv, _, args) => {
            expr_any(recv, p) || args.iter().any(|a| expr_any(a, p))
        }
        ExprKind::FnCall(_, args) | ExprKind::NamespacedCall { args, .. } => {
            args.iter().any(|a| expr_any(a, p))
        }
        ExprKind::If(c, t, e) => {
            expr_any(c, p) || expr_any(t, p) || e.as_ref().is_some_and(|x| expr_any(x, p))
        }
        ExprKind::Block(items) => items.iter().any(|e| expr_any(e, p)),
        _ => false,
    }
}

/// Member `init { m_x: v }` may fill ctor slot `i` only when the transform at
/// that slot is the route parameter itself (`in ctor(x) => x`): the pin is
/// then the argument. A member derived from it (`=> x + 1`) or a constant
/// default (`=> 0`) supplies no argument; its pin overrides after the deploy.
fn transform_maps_ctor_param_to_init_pin(transform: &MemberTransform, param_idx: usize) -> bool {
    let Some(param_name) = transform.params.get(param_idx).and_then(pattern_ident) else {
        return false;
    };
    matches!(&transform.body.kind, ExprKind::Ident(b) if b == param_name)
}

fn param_is_address(ty: &Type) -> bool {
    matches!(ty, Type::Simple(s) if s == "address") || typed_address_entity(ty).is_some()
}

fn typed_address_entity(ty: &Type) -> Option<&str> {
    match ty {
        Type::TypedAddress(name) => Some(name.as_str()),
        Type::Generic(name, params) if name == "Address" => match params.as_slice() {
            [Type::Simple(entity)] => Some(entity.as_str()),
            _ => None,
        },
        _ => None,
    }
}

fn init_route_is_unary_address(entity: &Entity) -> bool {
    match find_init_route(entity).map(|r| r.params.as_slice()) {
        Some([p]) => param_is_address(&p.ty),
        _ => false,
    }
}

fn sibling_for_typed_address<'a>(
    ty: &Type,
    siblings: &'a [(&'a str, &'a str)],
) -> Option<&'a str> {
    let ename = typed_address_entity(ty)?;
    siblings
        .iter()
        .find(|(_, e)| *e == ename)
        .map(|(n, _)| *n)
}

/// Map each init-route parameter to an `init { ... }` pin, a sibling instance,
/// the invariant handler, a dummy holder, or a per-type default.
/// Constructor transform `Ident` patterns (non-mapping members) are the
/// primary source: `init { m_quorum: 1000 }` fills the `quorum` slot of
/// `constructor(_, _, _, _, quorum)`.
pub(crate) fn resolve_init_route_args<'a>(
    fill: InitRouteFill<'a>,
) -> Vec<(&'a Type, InitRouteArg<'a>)> {
    let Some(route) = find_init_route(fill.entity) else {
        return Vec::new();
    };
    if let Some(args) = fill.explicit_args {
        assert_eq!(args.len(), route.params.len(), "I19: invalid construct arity");
        return route.params.iter().zip(args).map(|(p, a)| (&p.ty, InitRouteArg::Expr(a))).collect();
    }
    let route_name = route.name.as_str();
    let unary = init_route_is_unary_address(fill.entity);
    route
        .params
        .iter()
        .enumerate()
        .map(|(i, p)| {
            let mut from_init: Option<&Expr> = None;
            for m in &fill.entity.members {
                if is_mapping_type(&m.ty) {
                    continue;
                }
                for t in &m.transforms {
                    if t.route_name != route_name {
                        continue;
                    }
                    if t.params.get(i).and_then(pattern_ident).is_none() {
                        continue;
                    }
                    if let Some((_, expr)) = fill.init_state.iter().find(|(n, _)| n == &m.name) {
                        if transform_maps_ctor_param_to_init_pin(t, i) {
                            from_init = Some(expr);
                            break;
                        }
                    }
                }
                if from_init.is_some() {
                    break;
                }
            }
            if from_init.is_none() {
                if let Some(m) = fill
                    .entity
                    .members
                    .iter()
                    .find(|m| m.is_identity && m.name == p.name)
                {
                    if let Some((_, expr)) = fill.init_state.iter().find(|(n, _)| n == &m.name) {
                        from_init = Some(expr);
                    }
                }
            }
            let arg = if let Some(expr) = from_init {
                // A pin that names a sibling instance resolves to that
                // instance's deployed address (both renderers), not to the
                // bare name.
                if let ExprKind::Ident(n) = &expr.kind {
                    if let Some((inst, _)) =
                        fill.siblings.iter().find(|(inst, _)| *inst == n.as_str())
                    {
                        return (&p.ty, InitRouteArg::SiblingInstance(inst));
                    }
                }
                InitRouteArg::Expr(expr)
            } else if let Some(inst) = sibling_for_typed_address(&p.ty, fill.siblings) {
                InitRouteArg::SiblingInstance(inst)
            } else if param_is_address(&p.ty) {
                unmatched_address_arg(fill, unary)
            } else {
                InitRouteArg::Default
            };
            (&p.ty, arg)
        })
        .collect()
}

fn unmatched_address_arg<'a>(fill: InitRouteFill<'a>, unary: bool) -> InitRouteArg<'a> {
    let deployer = fill
        .deploy
        .first()
        .or_else(|| fill.senders.first());
    if unary {
        if let Some(s) = deployer {
            return InitRouteArg::Expr(s);
        }
    }
    if fill.handler_unmatched_address {
        return InitRouteArg::Handler;
    }
    if fill.dummy_unmatched_address {
        if let Some(s) = deployer {
            return InitRouteArg::Expr(s);
        }
        return InitRouteArg::DummyHolder;
    }
    InitRouteArg::Default
}

/// `init { ... }` fields written after the deploy. Every pin overrides what
/// the init route wrote, as in Lean's start state (`{ State with m := pin }`):
/// a pin that also supplies a `deploy*` argument is written again, so a member
/// the constructor derives from it (`in constructor(seed) => seed + 1`) still
/// starts at its own pin. Identity pins only travel as arguments.
pub(crate) fn leftover_init_state(
    entity: &Entity,
    init_state: &[(String, Expr)],
) -> Vec<(String, Expr)> {
    let stored = pins_stored_by_init_route(entity, init_state);
    init_state
        .iter()
        .filter(|(n, _)| !entity.members.iter().any(|m| m.is_identity && &m.name == n))
        .filter(|(n, _)| !stored.contains(n))
        .cloned()
        .collect()
}

/// Pins the init route already stores unchanged: the pin supplies a `deploy*`
/// argument (the first member to map that parameter, as
/// [`resolve_init_route_args`] picks it) and the member's transform is that
/// parameter itself (`in constructor(q) => q`). Writing them again is a no-op.
fn pins_stored_by_init_route(entity: &Entity, init_state: &[(String, Expr)]) -> HashSet<String> {
    let mut stored = HashSet::new();
    let Some(route) = find_init_route(entity) else {
        return stored;
    };
    for i in 0..route.params.len() {
        let source = entity.members.iter().filter(|m| !is_mapping_type(&m.ty)).find_map(|m| {
            m.transforms
                .iter()
                .filter(|t| t.route_name == route.name)
                .find(|t| {
                    t.params.get(i).and_then(pattern_ident).is_some()
                        && init_state.iter().any(|(n, _)| n == &m.name)
                        && transform_maps_ctor_param_to_init_pin(t, i)
                })
                .map(|t| (m, t))
        });
        if let Some((m, t)) = source {
            let param = t.params.get(i).and_then(pattern_ident);
            if matches!(&t.body.kind, ExprKind::Ident(b) if Some(b.as_str()) == param) {
                stored.insert(m.name.clone());
            }
        }
    }
    stored
}

fn render_init_route_arg_sol(
    entity: &Entity,
    arg: InitRouteArg<'_>,
    ty: &Type,
    deploy_ctx: Option<&MultiFactoryDeployCtx<'_>>,
) -> String {
    match arg {
        InitRouteArg::Expr(expr) => {
            if is_address_type(ty) {
                return gen_address_expr_test(expr, entity);
            }
            gen_expr_test(expr, entity).unwrap_or_else(|| default_value_for_type(ty))
        }
        InitRouteArg::DummyHolder => DUMMY_HOLDER_SOL.to_string(),
        InitRouteArg::Handler => "address(_handler)".to_string(),
        InitRouteArg::SiblingInstance(inst) => deploy_ctx
            .map(|ctx| ctx.sibling_instance_ref_sol(inst))
            .unwrap_or_else(|| format!("address(_{inst})")),
        InitRouteArg::Default => {
            // A record or enum zero from the entity's own declarations
            // (`Packet({..})`, `Lane(0)`), named as the test contract sees it.
            harness_zero_value(entity, ty)
        }
    }
}

fn render_init_route_args_sol(
    fill: InitRouteFill<'_>,
    deploy_ctx: Option<&MultiFactoryDeployCtx<'_>>,
) -> Vec<String> {
    resolve_init_route_args(fill)
        .into_iter()
        .map(|(ty, arg)| render_init_route_arg_sol(fill.entity, arg, ty, deploy_ctx))
        .collect()
}

fn identity_ctor_args_sol(
    entity: &Entity,
    init_state: &[(String, Expr)],
    siblings: &[(&str, &str)],
    deploy_ctx: Option<&MultiFactoryDeployCtx<'_>>,
) -> Vec<String> {
    entity
        .members
        .iter()
        .filter(|m| m.is_identity)
        .map(|m| {
            if let Some((_, expr)) = init_state.iter().find(|(n, _)| n == &m.name) {
                if let ExprKind::Ident(n) = &expr.kind {
                    if siblings.iter().any(|(inst, _)| *inst == n.as_str()) {
                        return deploy_ctx
                            .map(|ctx| ctx.sibling_instance_ref_sol(n))
                            .unwrap_or_else(|| format!("address(_{n})"));
                    }
                }
                gen_expr_test_typed(expr, entity, &m.ty, None)
            } else {
                default_value_for_type(&m.ty)
            }
        })
        .collect()
}

fn identity_deploy_args_default(entity: &Entity) -> Vec<String> {
    entity
        .members
        .iter()
        .filter(|m| m.is_identity)
        .map(|m| harness_zero_value(entity, &m.ty))
        .collect()
}

fn factory_deploy_args_default(entity: &Entity) -> Vec<String> {
    let mut args = identity_deploy_args_default(entity);
    args.extend(init_route_ctor_arg_defaults(entity));
    args
}

fn factory_deploy_args_with_pins(entity: &Entity, init_state: &[(String, Expr)]) -> Vec<String> {
    let mut args = identity_ctor_args_sol(entity, init_state, &[], None);
    args.extend(init_route_ctor_arg_defaults(entity));
    args
}

fn invariant_init_fill<'a>(
    entity: &'a Entity,
    explicit_args: Option<&'a [Expr]>,
    init_state: &'a [(String, Expr)],
    deploy: &'a [Expr],
    senders: &'a [Expr],
    siblings: &'a [(&'a str, &'a str)],
    handler_unmatched_address: bool,
) -> InitRouteFill<'a> {
    InitRouteFill {
        entity,
        explicit_args,
        init_state,
        deploy,
        senders,
        dummy_unmatched_address: true,
        handler_unmatched_address,
        siblings,
    }
}

/// An invariant instance's identity arguments, as `identity_ctor_args_sol`,
/// with each pinned value printed through the checked frame and its
/// statements (an array literal's elements) written to `out` first.
fn invariant_identity_args(
    entity: &Entity,
    init_state: &[(String, Expr)],
    siblings: &[(&str, &str)],
    deploy_ctx: Option<&MultiFactoryDeployCtx<'_>>,
    out: &mut String,
) -> Vec<String> {
    entity
        .members
        .iter()
        .filter(|m| m.is_identity)
        .map(|m| match init_state.iter().find(|(n, _)| n == &m.name) {
            Some((_, expr)) => {
                if let ExprKind::Ident(n) = &expr.kind {
                    if siblings.iter().any(|(inst, _)| *inst == n.as_str()) {
                        return deploy_ctx
                            .map(|ctx| ctx.sibling_instance_ref_sol(n))
                            .unwrap_or_else(|| format!("address(_{n})"));
                    }
                }
                match spec_frame_print_lines_in(expr, true) {
                    Some((lines, v)) if !lines.is_empty() => {
                        for l in lines {
                            out.push_str(&format!("        {l}\n"));
                        }
                        v
                    }
                    _ => gen_expr_test_typed(expr, entity, &m.ty, None),
                }
            }
            None => default_value_for_type(&m.ty),
        })
        .collect()
}

fn invariant_factory_deploy_args(
    entity: &Entity,
    init_state: &[(String, Expr)],
    inv: &InvariantDecl,
    siblings: &[(&str, &str)],
    deploy_ctx: Option<&MultiFactoryDeployCtx<'_>>,
    out: &mut String,
) -> Vec<String> {
    let mut args = invariant_identity_args(entity, init_state, siblings, deploy_ctx, out);
    let fill = invariant_init_fill(
        entity,
        inv.constructor_args(),
        init_state,
        &inv.deploy,
        &inv.senders,
        siblings,
        true,
    );
    args.extend(render_init_route_args_sol(fill, deploy_ctx));
    args
}

/// An invariant `check`: through the frame, or, when it reads storage no
/// getter returns (a whole member map), the view helper `_cam_inv_*` of the
/// entity's test-only harness (`entity_helper`).
fn invariant_check(program: &Program, inv: &InvariantDecl, idx: usize, check: &Expr, sut_var: &str, out: &mut String) -> String {
    if let Some((entity, instance)) = entity_helper(inv, check) {
        let var = match instance {
            Some(inst) => format!("_{inst}"),
            None => sut_var.to_owned(),
        };
        // `payable`: an entity with a payable `receive` / `fallback` only
        // converts from an `address payable`.
        return format!("{}(payable(address({var}))).{}()", cam_harness_name(&entity), helper_fn_name(inv, idx));
    }
    invariant_position(check, out)
}

fn cam_harness_name(entity: &str) -> String {
    format!("{entity}_CamHarness")
}

fn helper_fn_name(inv: &InvariantDecl, idx: usize) -> String {
    format!("_cam_inv_{}_{}", sanitize_test_name(&inv.name), idx)
}

/// `expr` in the checked specifications of `owner`. Only there: a property and
/// the tests derived from it share expression ids, each with its own checked
/// form of the same expression.
fn spec_lookup(owner: &str, expr: &Expr) -> Option<(crate::ir::checked::CheckedSpec, crate::ir::checked::TExpr)> {
    SPEC_FRAME.with(|f| {
        let f = f.borrow();
        f.specs.get(owner)?.iter().find_map(|s| Some((s.clone(), s.expr(expr.id)?.clone())))
    })
}

fn invariant_owner(inv: &InvariantDecl) -> String {
    format!("invariant \"{}\"", inv.name)
}

/// The entity (and instance) whose test-only harness runs `check`: one the
/// frame cannot print because it reads storage no getter returns (P11b-6f,
/// owner decision 2c). Validation refuses (X01) a check neither prints.
fn entity_helper(inv: &InvariantDecl, check: &Expr) -> Option<(String, Option<String>)> {
    let (_, e) = spec_lookup(&invariant_owner(inv), check)?;
    if super::solidity::core::checked::spec_printable(&e).is_ok() {
        return None;
    }
    let instance = super::solidity::core::checked::entity_check_instance(&e, &super::solidity::active_ctx()).ok()?;
    let entity = match &instance {
        Some(i) => inv.instances.iter().find(|x| &x.name == i)?.entity.clone(),
        // The single-entity form's `_self`, or the multi form's first instance.
        None => inv.instances.first()?.entity.clone(),
    };
    Some((entity, instance))
}

/// The entity ctx (not the harness one): helper bodies read storage directly.
fn helper_entity_ctx() -> super::solidity::EvmCtx {
    let mut ctx = super::solidity::active_ctx();
    ctx.test_harness = false;
    ctx
}

/// P11b-6f (owner decision 2c): an invariant check that reads storage no
/// getter returns runs in a test-only subclass `<E>_CamHarness is <E>`, its
/// body printed from the checked IR inside the entity; the production
/// contract carries no test code. Returns the entities that got one.
fn emit_cam_harness_contracts(program: &Program, inv: &InvariantDecl, out: &mut String) -> Vec<String> {
    let ctx = helper_entity_ctx();
    let total_fns = SPEC_FRAME.with(|f| f.borrow().total_fns.clone());
    let mut bodies: Vec<(String, String)> = Vec::new();
    for (idx, check) in inv.checks.iter().enumerate() {
        let Some((entity_name, _)) = entity_helper(inv, check) else { continue };
        let entity = program.entities.iter().find(|e| e.name == entity_name).expect("invariant entity");
        let (spec, e) = spec_lookup(&invariant_owner(inv), check).expect("checked invariant check");
        let scratch = std::cell::RefCell::new(super::solidity::core::scratch::EmitScratch::new());
        let layout = super::solidity::evm::route::route_layout(entity, program, &ctx);
        let (lines, v) = super::solidity::core::checked::print_entity_check(&e, &spec.bindings, layout, &total_fns, &ctx, &scratch);
        super::solidity::core::scratch::with_active_scratch(|s| s.borrow_mut().absorb_helpers(&scratch.borrow()));
        let mut f = format!("    function {}() public view returns (bool) {{\n", helper_fn_name(inv, idx));
        for l in lines {
            f.push_str(&format!("        {l}\n"));
        }
        f.push_str(&format!("        return {v};\n    }}\n"));
        bodies.push((entity_name, f));
    }
    let mut entities: Vec<String> = Vec::new();
    for (e, _) in &bodies {
        if !entities.contains(e) {
            entities.push(e.clone());
        }
    }
    for name in &entities {
        let entity = program.entities.iter().find(|e| &e.name == name).expect("invariant entity");
        let identity: Vec<&crate::ast::Member> = entity.members.iter().filter(|m| m.is_identity).collect();
        let mut params = vec!["address factory_".to_string()];
        params.extend(identity.iter().map(|m| {
            format!("{} {}_", harness_sol_type(entity, &m.ty, true), m.name)
        }));
        let mut args = vec!["factory_".to_string()];
        args.extend(identity.iter().map(|m| format!("{}_", m.name)));
        let fns: Vec<&str> = bodies.iter().filter(|(e, _)| e == name).map(|(_, f)| f.as_str()).collect();
        if crate::codegen::solidity::core::ctx::active_upgrade_policy(name).is_some() {
            // Behind a proxy the harness is an implementation: `setUp` points
            // the proxy's ERC-1967 slot at it, and proxy storage is untouched.
            out.push_str(&format!(
                "/// Test-only: `{name}` plus the invariant checks that read its storage directly.\n\
                 /// `setUp` installs it as the proxy's implementation; the production\n\
                 /// contract carries no test code.\n\
                 contract {harness} is {name} {{\n    constructor() {{}}\n\n{fns}}}\n\n",
                harness = cam_harness_name(name),
                fns = fns.join("\n"),
            ));
            continue;
        }
        out.push_str(&format!(
            "/// Test-only: `{name}` plus the invariant checks that read its storage directly.\n\
             /// `setUp` swaps it in at the deployed address (`vm.etch`); the production\n\
             /// contract carries no test code.\n\
             contract {harness} is {name} {{\n    constructor({params}) {name}({args}) {{}}\n\n{fns}}}\n\n",
            harness = cam_harness_name(name),
            params = params.join(", "),
            args = args.join(", "),
            fns = fns.join("\n"),
        ));
    }
    entities
}

/// Swap the harness code in at the deployed instance `var`: built with the
/// instance's own factory and identity immutables, inside a snapshot so its
/// constructor leaves no state behind.
fn emit_cam_harness_etch(entity: &Entity, var: &str, out: &mut String) {
    if crate::codegen::solidity::core::ctx::active_upgrade_policy(&entity.name).is_some() {
        out.push_str(&format!(
            "        vm.store(address({var}), bytes32({slot}), bytes32(uint256(uint160(address(new {harness}())))));\n",
            slot = crate::codegen::solidity::evm::upgrade::IMPLEMENTATION_SLOT,
            harness = cam_harness_name(&entity.name),
        ));
        return;
    }
    let mut args = vec![format!("{var}._factory()")];
    args.extend(entity.members.iter().filter(|m| m.is_identity).map(|m| format!("{var}.{}()", m.name)));
    out.push_str("        {\n");
    out.push_str("            uint256 _cam_snap = vm.snapshotState();\n");
    out.push_str(&format!("            vm.prank({var}._factory());\n"));
    out.push_str(&format!(
        "            bytes memory _cam_code = address(new {}({})).code;\n",
        cam_harness_name(&entity.name),
        args.join(", ")
    ));
    out.push_str("            vm.revertToState(_cam_snap);\n");
    out.push_str(&format!("            vm.etch(address({var}), _cam_code);\n"));
    out.push_str("        }\n");
}

/// An invariant position printed through the checked harness frame (P11b-6e-3c),
/// its evaluation-order statements pushed to `out` first. Validation refuses
/// (X01) every position the frame cannot print.
fn invariant_position(expr: &Expr, out: &mut String) -> String {
    let (lines, v) = spec_frame_print_lines(expr).unwrap_or_else(|| {
        panic!("invariant position has no checked lowering; validation should have refused it (X01): {:?}", expr.kind)
    });
    for l in lines {
        out.push_str(&format!("        {l}\n"));
    }
    v
}

fn emit_handler_cam_wire_single(
    entity: &Entity,
    var_name: &str,
    inv: &InvariantDecl,
    out: &mut String,
) {
    let sends_value = crate::platform_throw::context_may_send_value(&inv.context);
    if sends_value {
        out.push_str(&format!("    uint256 public {TRACE_VALUE};\n"));
    }
    out.push_str("    constructor() {}\n\n");
    out.push_str(&format!(
        "    function cam_wire({} __target{}) public {{\n",
        entity.name,
        if sends_value { ", uint256 __value" } else { "" },
    ));
    out.push_str(&format!(
        "        require(address({}) == address(0), \"cam_wire: already wired\");\n",
        var_name
    ));
    out.push_str(&format!("        {} = __target;\n", var_name));
    if sends_value {
        out.push_str(&format!("        {TRACE_VALUE} = __value;\n"));
    }
    for binding in &inv.track {
        let lowered = invariant_position(&binding.value, out);
        out.push_str(&format!("        {} = {};\n", binding.name, lowered));
    }
    out.push_str("    }\n");
}

/// The handler field holding the value of the invariant's `ctx { msg::value }`
/// pin, which every action on a route that accepts one sends.
const TRACE_VALUE: &str = "__cam_msg_value";

/// The value `setUp` wires into the handler for a `ctx { msg::value }` pin: its
/// expression, or one random value for `*` (Lean's `∀` ranges over one value
/// per trace). It is kept to 128 bits so that no run can overflow a balance.
fn trace_value_arg(inv: &InvariantDecl, entity: &Entity) -> Option<String> {
    if !crate::platform_throw::context_may_send_value(&inv.context) {
        return None;
    }
    let pin = inv.context.entries.iter().find(|e| e.namespace == "msg" && e.field == "value")?;
    Some(match &pin.value {
        Some(v) => gen_expr_test(v, entity).unwrap_or_else(|| "0".to_string()),
        None => "uint256(uint128(vm.randomUint()))".to_string(),
    })
}

/// What `msg::value` reads in an invariant position: the trace's value
/// (`handler` reaches the handler's fields), or 0 where no value is sent.
fn trace_value_context(value: Option<String>) -> super::solidity::core::expr::TestCallContextGuard {
    super::solidity::core::expr::scoped_test_call_context(Some(super::solidity::core::expr::TestCallContext {
        sender: "msg.sender".to_string(),
        subject: String::new(),
        value,
    }))
}

/// Whether an action on `route` sends the trace's value.
fn action_sends_value(inv: &InvariantDecl, entity: &Entity, route: &str) -> bool {
    crate::platform_throw::context_may_send_value(&inv.context)
        && entity
            .routes
            .iter()
            .any(|r| r.name == route && !is_init_route_call(entity, route) && !crate::platform_throw::entry_rejects_value(entity, r))
}

/// The call options of an action.
fn trace_value_modifier(sends_value: bool) -> String {
    if sends_value { format!("{{value: {TRACE_VALUE}}}") } else { String::new() }
}

/// Funds `payer` for the trace's value, as `msg { value }` does in a test.
fn fund_trace_value(payer: &str, out: &mut String) {
    out.push_str(&format!(
        "        if ({payer}.balance < {TRACE_VALUE}) vm.deal({payer}, {TRACE_VALUE});\n"
    ));
}

/// U4-4c: multi-entity handler — empty ctor + `cam_wire` with one param per instance.
fn emit_handler_cam_wire_multi(entity_for_inst: &[(&str, &Entity)], inv: &InvariantDecl, out: &mut String) {
    let sends_value = crate::platform_throw::context_may_send_value(&inv.context);
    if sends_value {
        out.push_str(&format!("    uint256 public {TRACE_VALUE};\n"));
    }
    out.push_str("    constructor() {}\n\n");
    out.push_str("    function cam_wire(");
    let mut params: Vec<String> = entity_for_inst
        .iter()
        .map(|(n, e)| format!("{} __{}", e.name, n))
        .collect();
    if sends_value {
        params.push(format!("uint256 _{TRACE_VALUE}"));
    }
    out.push_str(&params.join(", "));
    out.push_str(") public {\n");
    for (inst_name, _) in entity_for_inst {
        out.push_str(&format!(
            "        require(address(_{}) == address(0), \"cam_wire: already wired\");\n",
            inst_name
        ));
        out.push_str(&format!("        _{} = __{};\n", inst_name, inst_name));
    }
    if sends_value {
        out.push_str(&format!("        {TRACE_VALUE} = _{TRACE_VALUE};\n"));
    }
    out.push_str("    }\n");
}

/// Deterministic `new Entity(factory, identity…)` — `initialize` is a later phase.
/// Deploy instances so that `Address<E>` ctor params see already-deployed
/// siblings. `inits` carries each instance's `init { ... }` pins (parallel to
/// `entity_for_inst`): a pin that names a sibling instance (`init vlt {
/// m_asset: tok }`) is a deploy-order edge the type graph cannot see — the
/// identity may be typed against an `extern entity` interface
/// (`Address<VaultAsset>`) while the instance is a concrete peer
/// (`ERC20Multi`).
/// Result of topo-sorting multi-entity invariant instances for deploy order.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct InstanceDeployOrderReport {
    pub order: Vec<usize>,
    /// `false` when sibling/typed-address edges contain a cycle — codegen falls
    /// back to declaration order `(0..n)` (U4-4c Step 0 / Step 1c).
    pub topological: bool,
}

/// The instance an `init` pin names: `tok`, or `tok as Address<I>` (C37).
fn pinned_instance(expr: &Expr) -> Option<&String> {
    match &expr.kind {
        ExprKind::Ident(name) => Some(name),
        ExprKind::Cast(inner, Type::TypedAddress(_)) => pinned_instance(inner),
        _ => None,
    }
}

pub(crate) fn instance_deploy_order_report(
    entity_for_inst: &[(String, &Entity)],
    inits: &[&[(String, Expr)]],
) -> InstanceDeployOrderReport {
    let n = entity_for_inst.len();
    let mut indeg = vec![0usize; n];
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n];
    for i in 0..n {
        if let Some(pins) = inits.get(i) {
            for (_, expr) in pins.iter() {
                let Some(name) = pinned_instance(expr) else { continue };
                if let Some(j) = entity_for_inst
                    .iter()
                    .position(|(inst, _)| inst == name)
                {
                    if i != j {
                        adj[j].push(i);
                        indeg[i] += 1;
                    }
                }
            }
        }
        let Some(route) = find_init_route(entity_for_inst[i].1) else {
            continue;
        };
        for p in &route.params {
            let Some(ename) = typed_address_entity(&p.ty) else {
                continue;
            };
            if let Some(j) = entity_for_inst.iter().position(|(_, e)| e.name == ename) {
                if i != j {
                    adj[j].push(i);
                    indeg[i] += 1;
                }
            }
        }
    }
    let mut q: Vec<usize> = (0..n).filter(|&i| indeg[i] == 0).collect();
    let mut order = Vec::with_capacity(n);
    while let Some(i) = q.pop() {
        order.push(i);
        for &k in &adj[i] {
            indeg[k] -= 1;
            if indeg[k] == 0 {
                q.push(k);
            }
        }
    }
    if order.len() == n {
        InstanceDeployOrderReport {
            order,
            topological: true,
        }
    } else {
        InstanceDeployOrderReport {
            order: (0..n).collect(),
            topological: false,
        }
    }
}

pub(crate) fn instance_deploy_order(
    entity_for_inst: &[(String, &Entity)],
    inits: &[&[(String, Expr)]],
) -> Vec<usize> {
    instance_deploy_order_report(entity_for_inst, inits).order
}

/// One row of the U4-4c Step 0 multi-invariant deploy-order inventory (T8).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MultiInvariantDeployInventoryRow {
    pub invariant_name: String,
    pub instance_names: Vec<String>,
    pub deploy_order: Vec<String>,
    pub topological: bool,
    /// `(instance, sibling)` pairs where deploy needs a sibling that sorts
    /// after it in the resolved order — Step 1c must emit `predict*` for these.
    pub forward_sibling_refs: Vec<(String, String)>,
}

pub fn multi_invariant_deploy_inventory_row(
    program: &Program,
    inv: &InvariantDecl,
) -> Option<MultiInvariantDeployInventoryRow> {
    if inv.is_single_entity() {
        return None;
    }
    let entity_for_inst: Vec<(String, &Entity)> = inv
        .instances
        .iter()
        .map(|inst| {
            let entity = program
                .entities
                .iter()
                .find(|e| e.name == inst.entity)
                .unwrap_or_else(|| panic!("unknown entity '{}' in invariant '{}'", inst.entity, inv.name));
            (inst.name.clone(), entity)
        })
        .collect();
    let inits: Vec<&[(String, Expr)]> = inv
        .instances
        .iter()
        .map(|i| i.init.as_slice())
        .collect();
    let report = instance_deploy_order_report(&entity_for_inst, &inits);
    let deploy_order: Vec<String> = report
        .order
        .iter()
        .map(|&idx| entity_for_inst[idx].0.clone())
        .collect();
    let pos: std::collections::HashMap<&str, usize> = deploy_order
        .iter()
        .enumerate()
        .map(|(p, name)| (name.as_str(), p))
        .collect();
    let mut forward_sibling_refs = Vec::new();
    let instance_set: std::collections::HashSet<&str> = entity_for_inst
        .iter()
        .map(|(n, _)| n.as_str())
        .collect();
    for (idx, (inst_name, entity)) in entity_for_inst.iter().enumerate() {
        let inst_init = inits.get(idx).copied().unwrap_or(&[]);
        for (_, expr) in inst_init {
            if let Some(sib) = pinned_instance(expr) {
                if !instance_set.contains(sib.as_str()) {
                    continue;
                }
                let my_pos = pos[inst_name.as_str()];
                let sib_pos = pos[sib.as_str()];
                if sib_pos > my_pos {
                    forward_sibling_refs.push((inst_name.clone(), sib.clone()));
                }
            }
        }
        let Some(route) = find_init_route(entity) else {
            continue;
        };
        for p in &route.params {
            let Some(ename) = typed_address_entity(&p.ty) else {
                continue;
            };
            if let Some(j) = entity_for_inst.iter().position(|(_, e)| e.name == ename) {
                let sib_name = &entity_for_inst[j].0;
                let my_pos = pos[inst_name.as_str()];
                let sib_pos = pos[sib_name.as_str()];
                if sib_pos > my_pos {
                    forward_sibling_refs.push((inst_name.clone(), sib_name.clone()));
                }
            }
        }
    }
    forward_sibling_refs.sort();
    forward_sibling_refs.dedup();
    Some(MultiInvariantDeployInventoryRow {
        invariant_name: inv.name.clone(),
        instance_names: entity_for_inst.iter().map(|(n, _)| n.clone()).collect(),
        deploy_order,
        topological: report.topological,
        forward_sibling_refs,
    })
}

fn init_route_ctor_arg_defaults(entity: &Entity) -> Vec<String> {
    render_init_route_args_sol(InitRouteFill::unit_defaults(entity), None)
}

fn init_route_arg_exprs_sol(entity: &Entity, args: &[Expr]) -> Vec<String> {
    let Some(route) = find_init_route(entity) else {
        return args
            .iter()
            .map(|a| gen_expr_test(a, entity).unwrap_or_else(|| "0".to_string()))
            .collect();
    };
    args.iter()
        .zip(route.params.iter())
        .map(|(a, p)| gen_expr_test_typed(a, entity, &p.ty, None))
        .collect()
}

/// When every unit test shares the same lowered `call constructor` / default
/// `msg { sender }` prefix, hoist it into `setUp()` once.
struct CtorHarness {
    init_args: String,
    prank_sender: Option<String>,
}

fn test_body_calls_constructor(entity: &Entity, body: &[TestStep]) -> bool {
    body.iter().any(|s| {
        matches!(s, TestStep::Call { route, .. } if is_init_route_call(entity, route))
    })
}

fn resolve_test_expr(
    expr: &Expr,
    lets: &std::collections::HashMap<String, String>,
    entity: &Entity,
) -> String {
    if let ExprKind::Ident(name) = &expr.kind {
        if let Some(v) = lets.get(name) {
            return v.clone();
        }
    }
    gen_expr_test(expr, entity).unwrap_or_else(|| "0".to_string())
}

/// Lower init-route ctor args for harness hoist / factory deploy with correct
/// `address` typing (bare small integer literals are invalid as `address`).
fn typed_test_expr_with_lets(
    expr: &Expr,
    entity: &Entity,
    ty: &Type,
    let_exprs: &std::collections::HashMap<String, Expr>,
) -> String {
    if let ExprKind::Ident(name) = &expr.kind {
        if let Some(val) = let_exprs.get(name) {
            return gen_expr_test_typed(val, entity, ty, None);
        }
    }
    gen_expr_test_typed(expr, entity, ty, None)
}

fn resolve_init_route_ctor_args_for_test(
    entity: &Entity,
    args: &[Expr],
    lets: &std::collections::HashMap<String, String>,
    let_exprs: &std::collections::HashMap<String, Expr>,
) -> String {
    let route = find_init_route(entity);
    let empty_params: &[crate::ast::Param] = &[];
    let params = route
        .map(|r| r.params.as_slice())
        .unwrap_or(empty_params);
    args.iter()
        .enumerate()
        .map(|(i, arg)| {
            if let Some(p) = params.get(i) {
                if let ExprKind::Ident(name) = &arg.kind {
                    if let Some(val) = let_exprs.get(name) {
                        return gen_expr_test_typed(val, entity, &p.ty, None);
                    }
                }
                return gen_expr_test_typed(arg, entity, &p.ty, None);
            }
            resolve_test_expr(arg, lets, entity)
        })
        .collect::<Vec<_>>()
        .join(", ")
}

thread_local! {
    /// The `sys { origin }` a test or fuzz body set: every prank after it
    /// carries it as `tx.origin`.
    static TEST_ORIGIN: std::cell::RefCell<Option<String>> = const { std::cell::RefCell::new(None) };
}

/// Clears the test origin for one test or fuzz body.
struct TestOriginScope;

impl TestOriginScope {
    fn begin() -> Self {
        TEST_ORIGIN.with(|o| *o.borrow_mut() = None);
        TestOriginScope
    }
}

impl Drop for TestOriginScope {
    fn drop(&mut self) {
        TEST_ORIGIN.with(|o| *o.borrow_mut() = None);
    }
}

/// `vm.startPrank` for `sender`, with the test origin when one is set.
fn start_prank_stmt(sender_sol: &str) -> String {
    match TEST_ORIGIN.with(|o| o.borrow().clone()) {
        Some(origin) => format!("        vm.startPrank({sender_sol}, {origin});\n"),
        None => format!("        vm.startPrank({sender_sol});\n"),
    }
}

fn gen_msg_sender_start_prank(sender_sol: &str, out: &mut String) {
    out.push_str("        vm.stopPrank();\n");
    out.push_str(&start_prank_stmt(sender_sol));
}

/// The value of `entity`'s constant `name` from the checked program, printed
/// for the test contract (its sibling constants by their bare names).
fn checked_const_value(entity: &Entity, name: &str) -> String {
    SPEC_FRAME.with(|f| {
        let f = f.borrow();
        let value = f
            .constants
            .get(&(entity.name.clone(), name.to_owned()))
            .unwrap_or_else(|| panic!("constant `{}::{name}` has no checked value; validation refuses it", entity.name));
        let frame = super::solidity::core::checked::HarnessFrame {
            entity: entity.name.clone(),
            subject: String::new(),
            instances: HashMap::new(),
            msg_sender: "address(this)".into(),
            sys_address: "address(this)".into(),
            sys_origin: None,
            handler: None,
        };
        let ctx = super::solidity::active_ctx();
        let (lines, v) = super::solidity::core::scratch::with_active_scratch(|scratch| {
            super::solidity::core::checked::print_spec_expr(value, &[], &HashMap::new(), &frame, &f.total_fns, &ctx, scratch)
        });
        assert!(lines.is_empty(), "a constant initializer needs no statements");
        v
    })
}

fn gen_entity_test_constants(entity: &Entity, out: &mut String) {
    gen_entity_test_constants_except(entity, &mut HashSet::new(), out)
}

/// [`gen_entity_test_constants`] for one of several entities sharing a test
/// contract: a name in `emitted` is not declared again. The spec frame reads
/// only its own entity's constants bare (others through their constant
/// library), so the frame entity goes first.
fn gen_entity_test_constants_except(entity: &Entity, emitted: &mut HashSet<String>, out: &mut String) {
    if entity.constants.is_empty() {
        return;
    }
    for c in entity.constants.iter().filter(|c| emitted.insert(c.name.clone())) {
        let ty = harness_sol_type(entity, &c.ty, true);
        let val = checked_const_value(entity, &c.name);
        out.push_str(&format!(
            "    {} private constant {} = {};\n",
            ty, c.name, val
        ));
    }
    out.push('\n');
}

fn extract_ctor_msg_pattern(entity: &Entity, body: &[TestStep]) -> Option<(String, Option<String>)> {
    let mut lets: std::collections::HashMap<String, String> = std::collections::HashMap::new();
    let mut let_exprs: std::collections::HashMap<String, Expr> = std::collections::HashMap::new();
    let mut i = 0;
    while i < body.len() {
        match &body[i] {
            TestStep::Let { name, ty: _, value } => {
                let_exprs.insert(name.clone(), value.clone());
                lets.insert(name.clone(), let_text(name, value));
                i += 1;
            }
            TestStep::SetContext { namespace, fields } if namespace == "msg" => {
                if let Some(TestStep::Call { route, args, .. }) = body.get(i + 1) {
                    if is_init_route_call(entity, route) && !args.is_empty() {
                        let init_args = resolve_init_route_ctor_args_for_test(
                            entity,
                            args,
                            &lets,
                            &let_exprs,
                        );
                        let addr_ty = Type::Simple("address".to_string());
                        let sender_sol = fields
                            .iter()
                            .find(|(k, _)| k == "sender")
                            .map(|(_, sender_expr)| {
                                typed_test_expr_with_lets(
                                    sender_expr,
                                    entity,
                                    &addr_ty,
                                    &let_exprs,
                                )
                            });
                        let prank = sender_sol.filter(|s| s == &init_args);
                        return Some((init_args, prank));
                    }
                }
                i += 1;
            }
            TestStep::Call { route, args, .. } if is_init_route_call(entity, route) => {
                if args.is_empty() {
                    return None;
                }
                let init_args =
                    resolve_init_route_ctor_args_for_test(entity, args, &lets, &let_exprs);
                let prank = if let Some(TestStep::SetContext { namespace, fields }) = body.get(i + 1) {
                    if namespace == "msg" {
                        let addr_ty = Type::Simple("address".to_string());
                        let sender_sol = fields
                            .iter()
                            .find(|(k, _)| k == "sender")
                            .map(|(_, sender_expr)| {
                                typed_test_expr_with_lets(
                                    sender_expr,
                                    entity,
                                    &addr_ty,
                                    &let_exprs,
                                )
                            });
                        sender_sol.filter(|s| s == &init_args)
                    } else {
                        None
                    }
                } else {
                    None
                };
                return Some((init_args, prank));
            }
            TestStep::Assume { .. } | TestStep::Bound { .. } => i += 1,
            _ => return None,
        }
    }
    None
}

fn try_hoist_ctor_harness(
    entity: &Entity,
    tests: &[&TestDecl],
    fuzzes: &[&FuzzDecl],
    deterministic: bool,
) -> Option<CtorHarness> {
    if !deterministic || !has_non_identity_init_params(entity) || tests.is_empty() {
        return None;
    }
    // The hoisted instance is every body's default instance: a body that
    // uses one without constructing it would see the hoisted arguments,
    // and a body deploying the entity at the default identity would collide
    // with it.
    if suite_deploys_host_at_default_identity(entity, tests, fuzzes)
        || tests.iter().any(|t| body_uses_default_instance(entity, &t.body, pins_seed_storage(entity, &t.init_state)))
        || fuzzes.iter().any(|f| body_uses_default_instance(entity, &f.body, pins_seed_storage(entity, &f.init_state)))
    {
        return None;
    }
    if tests.iter().map(|t| &t.body).chain(fuzzes.iter().map(|f| &f.body))
        .any(|b| {
            init_route_call_observes_effects(entity, b)
                || first_init_call_needs_fresh_slot(entity, b)
                || first_init_call_under_sender(entity, b)
                || first_init_call_funded(entity, b)
                || init_args_read_call_context(entity, b)
        })
    {
        return None;
    }
    let mut pattern: Option<(String, Option<String>)> = None;
    // Each body's init arguments print as that body prints them, so the
    // comparison with the hoisted call is like for like.
    let subject = entity_var_name(&entity.name);
    for t in tests {
        if init_route_call_expects_throw(entity, &t.body) {
            continue;
        }
        let _spec = SpecActiveGuard::begin(format!("test \"{}\"", t.name), &entity.name, &subject, &[], &t.body);
        let Some(p) = extract_ctor_msg_pattern(entity, &t.body) else {
            continue;
        };
        match &pattern {
            None => pattern = Some(p),
            Some(prev) if prev == &p => {}
            _ => return None,
        }
    }
    for f in fuzzes {
        if init_route_call_expects_throw(entity, &f.body) {
            continue;
        }
        if !test_body_calls_constructor(entity, &f.body) {
            continue;
        }
        // `setUp` has no fuzz parameters to pass.
        let reads_params = f.body.iter().any(|s| match s {
            TestStep::Call { route, args, .. } if is_init_route_call(entity, route) => {
                args.iter().any(|a| f.params.iter().any(|p| expr_mentions_ident(a, &p.name)))
            }
            _ => false,
        });
        if reads_params {
            return None;
        }
        let _spec = SpecActiveGuard::begin(format!("fuzz \"{}\"", f.name), &entity.name, &subject, &f.params, &f.body);
        let Some(p) = extract_ctor_msg_pattern(entity, &f.body) else {
            continue;
        };
        match &pattern {
            None => pattern = Some(p),
            Some(prev) if prev == &p => {}
            _ => return None,
        }
    }
    let (init_args, prank_sender) = pattern?;
    Some(CtorHarness {
        init_args,
        prank_sender,
    })
}

/// Some body deploys the entity under test at its default identity (every
/// identity pin absent or a literal zero / `false`): the slot a hoisted
/// `setUp` instance occupies.
fn suite_deploys_host_at_default_identity(host: &Entity, tests: &[&TestDecl], fuzzes: &[&FuzzDecl]) -> bool {
    let default_pin = |e: &Expr| match &e.kind {
        ExprKind::IntLiteral(v) => *v == cambrian_core::U256::ZERO,
        ExprKind::BoolLiteral(b) => !b,
        _ => false,
    };
    let at_default = |steps: &[TestStep]| {
        steps.iter().any(|step| match step {
            TestStep::DeployPeer { entity, init_state, .. } if entity == &host.name => {
                host.members.iter().filter(|m| m.is_identity).all(|m| {
                    init_state.iter().find(|(f, _)| f == &m.name).is_none_or(|(_, v)| default_pin(v))
                })
            }
            _ => false,
        })
    };
    tests.iter().any(|t| at_default(&t.body)) || fuzzes.iter().any(|f| at_default(&f.body))
}

/// An init `call` argument reads `msg::*` / `sys::*`, directly or through a
/// test `let`; `setUp` has no step context to evaluate it in.
fn init_args_read_call_context(entity: &Entity, steps: &[TestStep]) -> bool {
    let ctx_lets: Vec<&str> = steps
        .iter()
        .filter_map(|s| match s {
            TestStep::Let { name, value, .. } if expr_reads_call_context(value) => Some(name.as_str()),
            _ => None,
        })
        .collect();
    steps.iter().any(|s| match s {
        TestStep::Call { route, args, .. } if is_init_route_call(entity, route) => args.iter().any(|a| {
            expr_reads_call_context(a) || ctx_lets.iter().any(|n| expr_mentions_ident(a, n))
        }),
        _ => false,
    })
}

/// How to lower a subject `call constructor` when `setUp` already factory-deployed.
enum InitCallLowering {
    Elide,
    FactoryDeploy,
    InitializeOnInstance,
}

/// Lowering of a subject init `call` that was not elided. A re-init (the
/// subject was already initialized earlier in this body) expecting
/// `AlreadyInitialized` needs `initialize()` from the factory on the live
/// instance, hoisted or not (a second `deploy*` fails with 90001 or a CREATE2
/// collision instead). The first init of a body is the bootstrap even when
/// `setUp` hoisted it, so it never lowers to `initialize()`. `None` keeps the
/// `gen_call` default.
fn subject_init_call_lowering(
    entity: &Entity,
    ctor_hoisted: bool,
    subject_initialized: bool,
    assertions: &[PostCallAssert],
) -> Option<InitCallLowering> {
    if !has_non_identity_init_params(entity) {
        return None;
    }
    let expects_already_initialized = assertions.iter().any(|a| {
        matches!(a, PostCallAssert::Throw(r) if r.is_code(crate::platform_throw::ALREADY_INITIALIZED))
    });
    if expects_already_initialized && subject_initialized {
        Some(InitCallLowering::InitializeOnInstance)
    } else if ctor_hoisted {
        Some(InitCallLowering::FactoryDeploy)
    } else {
        None
    }
}

/// Post-call assertions that an elided (hoisted) init call cannot honour:
/// they observe the call itself rather than the resulting state.
fn assertion_observes_call(a: &PostCallAssert) -> bool {
    matches!(
        a,
        PostCallAssert::Throw(_)
            | PostCallAssert::Return(_)
            | PostCallAssert::ReturnTuple(_)
            | PostCallAssert::ReturnLens(_, _)
            | PostCallAssert::Effects(_)
    )
}

/// The body's first unqualified init `call` runs under `msg { sender: X }`,
/// so `X` calls `factory.deploy*`; a `setUp` deploy as the owner would not be
/// that call. An expected `FactoryUnauthorized` reverts on the factory auth
/// check before the CREATE2 slot matters, so it does not block the hoist.
fn first_init_call_under_sender(entity: &Entity, steps: &[TestStep]) -> bool {
    let mut sender = false;
    for (i, step) in steps.iter().enumerate() {
        match step {
            TestStep::SetContext { namespace, fields } if namespace == "msg" => {
                sender |= fields.iter().any(|(k, _)| k == "sender");
            }
            TestStep::Call { target: None, route, .. } if is_init_route_call(entity, route) => {
                return sender
                    && !collect_post_call_assertions(steps, i + 1).iter().any(|a| {
                        matches!(a, PostCallAssert::Throw(r) if r.is_code(crate::platform_throw::FACTORY_UNAUTHORIZED))
                    });
            }
            TestStep::DeployPeer { entity: e, .. } if e == &entity.name => return false,
            _ => {}
        }
    }
    false
}

/// The body's first unqualified init `call` carries a pending `msg { value }`:
/// that deploy is funded, which a `setUp` deploy (no value) would not be.
fn first_init_call_funded(entity: &Entity, steps: &[TestStep]) -> bool {
    let mut value = false;
    for step in steps {
        match step {
            TestStep::SetContext { namespace, fields } if namespace == "msg" => {
                value |= fields.iter().any(|(k, _)| k == "value");
            }
            TestStep::Call { target: None, route, .. } if is_init_route_call(entity, route) => return value,
            TestStep::Call { .. } => value = false,
            TestStep::DeployPeer { entity: e, .. } if e == &entity.name => return false,
            TestStep::DeployPeer { .. } => value = false,
            _ => {}
        }
    }
    false
}

/// Any unqualified init `call` whose assertions include `expect effects` /
/// `expect return`; such a body must deploy per test, so the suite does not hoist.
fn init_route_call_observes_effects(entity: &Entity, steps: &[TestStep]) -> bool {
    steps.iter().enumerate().any(|(i, step)| {
        matches!(step, TestStep::Call { target: None, route, .. } if is_init_route_call(entity, route))
            && collect_post_call_assertions(steps, i + 1)
                .iter()
                .any(|a| assertion_observes_call(a) && !matches!(a, PostCallAssert::Throw(_)))
    })
}

/// The body's first unqualified init `call` expects a throw other than
/// `FactoryUnauthorized`. That bootstrap must run against a fresh CREATE2
/// slot: under a `setUp` hoist the slot is occupied and the deploy reverts
/// without data before the constructor runs. `FactoryUnauthorized` reverts on
/// the factory auth check first, so it is unaffected. An init call after a
/// `deploy x = Entity(...)` of the subject targets that instance instead.
fn first_init_call_needs_fresh_slot(entity: &Entity, steps: &[TestStep]) -> bool {
    let Some(i) = steps.iter().position(|s| match s {
        TestStep::Call { target: None, route, .. } => is_init_route_call(entity, route),
        TestStep::DeployPeer { entity: e, .. } => e == &entity.name,
        _ => false,
    }) else {
        return false;
    };
    if matches!(steps[i], TestStep::DeployPeer { .. }) {
        return false;
    }
    collect_post_call_assertions(steps, i + 1).iter().any(|a| {
        matches!(a, PostCallAssert::Throw(r) if !r.is_code(crate::platform_throw::FACTORY_UNAUTHORIZED))
    })
}

/// Init-call args that are not plain names / literals, bound to locals so a
/// preceding `vm.expectRevert` binds to the init call, not to an argument's
/// own external call (e.g. `Entity.address()` → `predict*`).
fn bind_init_args_before_expect_revert(
    entity: &Entity,
    route: &str,
    args: &[Expr],
    step_idx: usize,
    let_types: &HashMap<String, String>,
    out: &mut String,
) -> Vec<Expr> {
    let Some(r) = entity.routes.iter().find(|r| r.name == route) else {
        return args.to_vec();
    };
    args.iter()
        .enumerate()
        .map(|(idx, arg)| {
            // An identifier may be a member, read through an external getter
            // that would take the expectation: it is bound too.
            let simple = matches!(
                &arg.kind,
                ExprKind::IntLiteral(_)
                    | ExprKind::BoolLiteral(_)
                    | ExprKind::StringLiteral(_)
                    | ExprKind::BytesLiteral(_)
            );
            match r.params.get(idx) {
                Some(p) if !simple => {
                    let name = format!("_cam_init_arg_{}_{}", step_idx, idx);
                    out.push_str(&format!(
                        "        {} {} = {};\n",
                        harness_sol_type(entity, &p.ty, true),
                        name,
                        gen_expr_test_typed(arg, entity, &p.ty, Some(let_types))
                    ));
                    harness_local(name)
                }
                _ => arg.clone(),
            }
        })
        .collect()
}

/// Identity pins feed the factory `deploy*` arguments of a subject init call;
/// bind non-trivial ones (e.g. `Peer.address(..)` predictions) before
/// `vm.expectRevert` so the expectation targets the deploy itself.
fn bind_identity_pins_before_expect_revert(
    entity: &Entity,
    pins: &[(String, Expr)],
    step_idx: usize,
    let_types: &HashMap<String, String>,
    out: &mut String,
) -> Vec<(String, Expr)> {
    pins.iter()
        .map(|(name, expr)| {
            let member = entity.members.iter().find(|m| m.is_identity && &m.name == name);
            let simple = matches!(
                &expr.kind,
                ExprKind::Ident(_) | ExprKind::IntLiteral(_) | ExprKind::BoolLiteral(_) | ExprKind::StringLiteral(_)
            );
            match member {
                Some(m) if !simple => {
                    let local = format!("_cam_init_id_{}_{}", step_idx, name);
                    out.push_str(&format!(
                        "        {} {} = {};\n",
                        harness_sol_type(entity, &m.ty, true),
                        local,
                        gen_expr_test_typed(expr, entity, &m.ty, Some(let_types))
                    ));
                    (name.clone(), harness_local(local))
                }
                _ => (name.clone(), expr.clone()),
            }
        })
        .collect()
}

/// `expect state` / `expect <pred>` of an init call that was elided (hoisted)
/// or lowered by the `msg` + ctor shortcut, checked against the live instance.
/// A `Throw` was already emitted as `vm.expectRevert` before the deploy.
fn emit_init_state_assertions(
    assertions: &[PostCallAssert],
    _program: &Program,
    entity: &Entity,
    _route: &str,
    subject_var: &str,
    test_name: &str,
    _ret_n: u32,
    let_types: &HashMap<String, String>,
    out: &mut String,
) {
    for a in assertions {
        match a {
            PostCallAssert::State(fields) => {
                gen_expect_state(entity, fields, subject_var, test_name, Some(let_types), out);
            }
            PostCallAssert::Pred(cond) => {
                gen_expect_pred(cond, test_name, out);
            }
            PostCallAssert::Throw(_) => {}
            _ => unreachable!("init shortcut with an assertion that observes the call"),
        }
    }
}

fn emit_unbound_expect(test_name: &str, out: &mut String) {
    out.push_str(&format!(
        "        assertTrue(false, \"test '{}': expect without a preceding call or deploy\");\n",
        test_name
    ));
}

/// True when this init `call` duplicates the ctor hoisted into `setUp` (happy-path noop).
fn hoisted_subject_init_call_should_elide(
    entity: &Entity,
    harness: &CtorHarness,
    call_var: &str,
    default_var: &str,
    route: &str,
    args: &[Expr],
    body: &[TestStep],
    step_idx: usize,
    lets: &std::collections::HashMap<String, String>,
    let_exprs: &std::collections::HashMap<String, Expr>,
    active_msg_prank: Option<&str>,
) -> bool {
    if call_var != default_var || !is_init_route_call(entity, route) {
        return false;
    }
    if collect_post_call_assertions(body, step_idx + 1)
        .iter()
        .any(assertion_observes_call)
    {
        return false;
    }
    let args_sol = resolve_init_route_ctor_args_for_test(entity, args, lets, let_exprs);
    if args_sol != harness.init_args {
        return false;
    }
    let effective_sender = active_msg_prank.or(harness.prank_sender.as_deref());
    match &harness.prank_sender {
        Some(expected) => effective_sender == Some(expected.as_str()),
        None => active_msg_prank.is_none(),
    }
}

fn should_skip_hoisted_msg(
    harness: Option<&CtorHarness>,
    namespace: &str,
    fields: &[(String, Expr)],
    entity: &Entity,
    lets: &std::collections::HashMap<String, String>,
) -> bool {
    let Some(h) = harness else {
        return false;
    };
    if namespace != "msg" {
        return false;
    }
    let Some(expected) = &h.prank_sender else {
        return false;
    };
    fields.iter().any(|(k, expr)| {
        k == "sender" && &resolve_test_expr(expr, lets, entity) == expected
    })
}

/// Solidity type of a `bound` parameter (falls back to `uint256`).
/// Foundry's `bound(...)` always returns `uint256`; we must cast the result
/// to the parameter's declared type so assignments like
/// `uint64 amount = uint256(bound(...))` do not fail solc 7407 (T-X-008 / T-G-001).
fn bound_param_sol_ty(entity: &Entity, params: &[Param], var: &str) -> String {
    params
        .iter()
        .find(|p| p.name == var)
        .map(|p| harness_sol_type(entity, &p.ty, true))
        .unwrap_or_else(|| "uint256".to_string())
}

/// One `bound x in lo..hi` step, as a Solidity assignment.
///
/// Addresses round-trip through `uint160` because `bound` is numeric and an
/// address is a number. That case is not a convenience: without it an
/// invariant cannot confine an actor to a finite set at all. The alternative
/// spelling, `assume p == <literal>`, rejects the call at odds of 2^-160, so
/// the action never executes and the check passes over a trace in which
/// nothing happened — a green suite that tested nothing. Bounding maps every
/// draw into the range instead of discarding it.
/// The steps of an invariant action body, in source order, ahead of the
/// action's route call. Single- and multi-entity handlers share this, so a
/// step kind is never lowered in one and dropped in the other. Validation
/// (I4) admits only these four kinds.
/// `counts_steps`: the invariant reads `trace::length`, which counts a skipped
/// step too.
fn emit_action_body_steps(entity: &Entity, params: &[Param], body: &[TestStep], counts_steps: bool, out: &mut String) {
    for step in body {
        match step {
            TestStep::Bound { var, lo, hi, inclusive } => {
                let lo_s = invariant_position(lo, out);
                let hi_s = invariant_position(hi, out);
                let ty = bound_param_sol_ty(entity, params, var);
                out.push_str(&emit_bound_step(var, &ty, &lo_s, &hi_s, *inclusive));
            }
            TestStep::Assume { cond } => {
                let c = invariant_position(cond, out);
                out.push_str(&format!("        vm.assume({});\n", c));
            }
            TestStep::SkipIf { cond } => {
                let c = invariant_position(cond, out);
                let exit = if counts_steps { "{ _traceLen++; return; }" } else { "return;" };
                out.push_str(&format!("        if ({c}) {exit}\n"));
            }
            // The clock is read through the cheatcodes: under via-IR and the
            // optimizer a second `block.number` in one function can reuse the
            // first, so a second `advanceTime` would roll to the same block.
            TestStep::AdvanceTime { secs } => {
                let secs = invariant_position(secs, out);
                out.push_str(&format!("        vm.warp(vm.getBlockTimestamp() + ({}));\n", secs));
                out.push_str("        vm.roll(vm.getBlockNumber() + 1);\n");
            }
            other => panic!("invariant action body step has no Foundry lowering; validation (I4) should have refused it: {:?}", other),
        }
    }
}

fn emit_bound_step(var: &str, ty: &str, lo: &str, hi: &str, inclusive: bool) -> String {
    let var = &test_local(var);
    // `lo..hi` excludes `hi`; `bound` takes an inclusive end.
    let end = |hi: String| if inclusive { hi } else { format!("({hi}) - 1") };
    if ty == "address" {
        // The bounds are address-shaped literals too — `gen_expr` has
        // already wrapped them as `address(uint160(…))` — so they need the
        // same trip to a number before `bound` will accept them (and before
        // an exclusive end is lowered by one).
        format!(
            "        {} = address(uint160(bound(uint256(uint160({})), uint256(uint160({})), {})));\n",
            var,
            var,
            lo,
            end(format!("uint256(uint160({hi}))")),
        )
    } else {
        format!("        {} = {}(bound({}, {}, {}));\n", var, ty, var, lo, end(hi.to_string()))
    }
}

pub fn generate_evm_tests(
    program: &Program,
    _deterministic: bool,
    inv_cfg: &crate::project::InvariantConfig,
) -> Vec<(String, String)> {
    // U4-6 Step 11: harness always uses CambrianFactory (project import stub).
    generate_evm_tests_for_project(program, true, inv_cfg, Some("Harness"), true)
}

pub fn generate_evm_tests_for_project(
    program: &Program,
    deterministic: bool,
    inv_cfg: &crate::project::InvariantConfig,
    project_name: Option<&str>,
    emit_harness_project_sol: bool,
) -> Vec<(String, String)> {
    generate_evm_tests_for_upgrades(
        program,
        deterministic,
        inv_cfg,
        project_name,
        emit_harness_project_sol,
        &Default::default(),
        true,
    )
}

/// The project's tests, with its upgradeable entities behind proxies.
pub fn generate_evm_tests_for_upgrades(
    program: &Program,
    deterministic: bool,
    inv_cfg: &crate::project::InvariantConfig,
    project_name: Option<&str>,
    emit_harness_project_sol: bool,
    upgrades: &crate::project::UpgradePlan,
    allow_constructor_payable: bool,
) -> Vec<(String, String)> {
    let expanded = crate::codegen::solidity::core::alias::expand_type_aliases(program);
    // Specifications are typed on the source, as validation types them: a
    // spelled-out alias can name a different type in the subject's scope
    // (an entity record shadowing the program one). Expression ids are shared.
    let _spec_guard = SpecFrameGuard::install(program);
    let program: &Program = &expanded;
    let _names = super::solidity::core::types::FileScopeNames::install(program);
    reset_active_ctx();
    let mut ctx = EvmCtx::build(program, deterministic, allow_constructor_payable);
    ctx.test_harness = true;
    ctx.upgrades = upgrades.clone();
    ctx.checked_options = super::solidity::core::option::CheckedOptions::of_program(program);
    set_active_ctx(ctx);
    reset_active_scratch();

    if program.tests.is_empty() && program.fuzz_tests.is_empty() && program.invariants.is_empty() {
        reset_active_ctx();
        return vec![];
    }

    let mut files = Vec::new();
    if emit_harness_project_sol {
        let pname = project_name.unwrap_or("Harness");
        let project_file = format!("_{}_project.sol", pname);
        let code = super::solidity::evm::gen_evm_solidity_project(program, deterministic, allow_constructor_payable, upgrades);
        let code = super::solidity::core::types::import_self(code, &project_file);
        files.push((format!("src/{}", project_file), code));
        for entity in &program.entities {
            let stub = format!(
                "// SPDX-License-Identifier: UNLICENSED\npragma solidity ^0.8.24;\n// Auto-generated stub: re-exports {} from the combined harness project file.\nimport \"./{}\";\n",
                entity.name, project_file,
            );
            files.push((format!("src/{}.sol", entity.name), stub));
        }
    }
    // Ordered: the files share one scratch, and callers get them in this order.
    let mut entities_with_tests = std::collections::BTreeSet::new();
    for t in &program.tests {
        entities_with_tests.insert(t.entity_name.clone());
    }
    for f in &program.fuzz_tests {
        entities_with_tests.insert(f.entity_name.clone());
    }

    for entity_name in &entities_with_tests {
        let entity = match program.entities.iter().find(|e| &e.name == entity_name) {
            Some(e) => e,
            None => continue,
        };
        let tests: Vec<&TestDecl> = program
            .tests
            .iter()
            .filter(|t| &t.entity_name == entity_name)
            .collect();
        let fuzzes: Vec<&FuzzDecl> = program
            .fuzz_tests
            .iter()
            .filter(|f| &f.entity_name == entity_name)
            .collect();
        if tests.is_empty() && fuzzes.is_empty() {
            continue;
        }

        let all_referenced_entities: Vec<&str> = tests
            .iter()
            .flat_map(|t| t.body.iter())
            .chain(fuzzes.iter().flat_map(|f| f.body.iter()))
            .filter_map(|step| {
                if let TestStep::SetRegistry { entity_name, .. } = step {
                    Some(entity_name.as_str())
                } else {
                    None
                }
            })
            .collect();
        let extra_entities: Vec<&Entity> = program
            .entities
            .iter()
            .filter(|e| {
                all_referenced_entities.contains(&e.name.as_str()) && e.name != *entity_name
            })
            .collect();

        let code = gen_test_contract(
            entity,
            &tests,
            &fuzzes,
            program,
            deterministic,
            project_name,
            &extra_entities,
        );
        files.push((format!("test/{}.t.sol", entity_name), code));
    }

    // Generate one Solidity file per invariant declaration: Handler + Invariant_<name>Test.
    // Single-entity invariants emit the legacy single-handler form. Multi-entity
    // (`for system`) invariants emit a Handler holding all instance handles.
    for inv in &program.invariants {
        if inv.emit_policy == crate::ast::InvariantEmitPolicy::Superseded {
            continue;
        }
        if inv.is_single_entity() {
            let entity = match program
                .entities
                .iter()
                .find(|e| e.name == inv.entity_name())
            {
                Some(e) => e,
                None => continue,
            };
            // The file is keyed by entity as well as by invariant name: two
            // entities may carry the same invariant title (a derived component
            // and its base routinely do), and a name-only key made the second
            // write clobber the first — the lost invariant was never run, and
            // nothing in the build output said so.
            let code = gen_invariant_file(
                entity,
                inv,
                inv_cfg,
                deterministic,
                program,
                project_name,
            );
            let fn_name = sanitize_test_name(&inv.name);
            files.push((
                format!("test/Invariant_{}_{}.t.sol", entity.name, fn_name),
                code,
            ));
        } else {
            let code = gen_invariant_multi_file(
                program,
                inv,
                inv_cfg,
                deterministic,
                project_name,
            );
            let fn_name = sanitize_test_name(&inv.name);
            files.push((format!("test/Invariant_{}.t.sol", fn_name), code));
        }
    }

    declare_test_file_helpers(&mut files, program, deterministic, upgrades, allow_constructor_payable);
    reset_active_ctx();
    files
}

/// The project file declares only the compiler helpers its own code calls
/// (`_cam_eq_*`, wrapping helpers, `std` helpers). A test file declares, at
/// file scope, the ones its code calls that the project file does not.
fn declare_test_file_helpers(
    files: &mut [(String, String)],
    program: &Program,
    deterministic: bool,
    upgrades: &crate::project::UpgradePlan,
    allow_constructor_payable: bool,
) {
    let ctx = super::solidity::active_ctx();
    let (eq, wrapping) = super::solidity::core::scratch::with_active_scratch(|s| {
        let s = s.borrow();
        (s.eq_helper_types(&None), s.wrapping_helper_set())
    });
    let mut candidates = split_helper_defs(&super::solidity::core::equality::gen_file_eq_helper_defs(program, &eq, &ctx));
    candidates.extend(split_helper_defs(&super::solidity::core::wrapping::gen_wrapping_helpers(&wrapping)));
    candidates.extend(split_helper_defs(&super::solidity::core::pure::all_stdlib_helper_defs()));
    let mut declared: Option<HashSet<String>> = None;
    for (path, text) in files.iter_mut() {
        if !path.starts_with("test/") {
            continue;
        }
        let needed = reachable_helpers(text, &candidates);
        if needed.is_empty() {
            continue;
        }
        let declared = declared.get_or_insert_with(|| {
            let project = super::solidity::evm::gen_evm_solidity_project(program, deterministic, allow_constructor_payable, upgrades);
            let free_fn = regex::Regex::new(r"(?m)^function ([A-Za-z_$][A-Za-z0-9_$]*)\(").unwrap();
            free_fn.captures_iter(&project).map(|c| c[1].to_string()).collect()
        });
        let defs: String = needed
            .into_iter()
            .filter(|(name, _)| !declared.contains(name))
            .map(|(_, def)| def)
            .collect();
        if defs.is_empty() {
            continue;
        }
        let at = text.rfind("\nimport ").map_or(0, |i| text[i + 1..].find('\n').map_or(text.len(), |j| i + 1 + j + 1));
        text.insert_str(at, &format!("\n{defs}"));
    }
}

/// Top-level `function` definitions of `text`, by name; comment lines go
/// with the function that follows them.
fn split_helper_defs(text: &str) -> Vec<(String, String)> {
    let name_re = regex::Regex::new(r"^function ([A-Za-z_$][A-Za-z0-9_$]*)\(").unwrap();
    let mut defs: Vec<(String, String)> = Vec::new();
    let mut pending = String::new();
    for line in text.lines() {
        if let Some(c) = name_re.captures(line) {
            defs.push((c[1].to_string(), std::mem::take(&mut pending)));
        } else if line.starts_with("//") || defs.is_empty() {
            pending.push_str(line);
            pending.push('\n');
            continue;
        }
        if let Some((_, def)) = defs.last_mut() {
            def.push_str(line);
            def.push('\n');
        }
    }
    defs.retain(|(_, d)| !d.trim().is_empty());
    defs
}

/// `text` calls the free function `name` (not a member `x.name(`).
fn calls_free_fn(text: &str, name: &str) -> bool {
    let pat = format!("{name}(");
    text.match_indices(&pat).any(|(i, _)| {
        !text[..i].chars().next_back().is_some_and(|c| c.is_ascii_alphanumeric() || c == '_' || c == '$' || c == '.')
            && !text[..i].ends_with("function ")
    })
}

/// The candidate helpers `text` calls, directly or through another one.
fn reachable_helpers(text: &str, candidates: &[(String, String)]) -> Vec<(String, String)> {
    let mut taken = vec![false; candidates.len()];
    loop {
        let mut grew = false;
        for (i, (name, _)) in candidates.iter().enumerate() {
            if taken[i] {
                continue;
            }
            let called = calls_free_fn(text, name)
                || candidates.iter().enumerate().any(|(j, (_, def))| taken[j] && calls_free_fn(def, name));
            if called {
                taken[i] = true;
                grew = true;
            }
        }
        if !grew {
            break;
        }
    }
    candidates.iter().zip(taken).filter(|(_, t)| *t).map(|(c, _)| c.clone()).collect()
}

/// Default tuning per generated profile. A project can do
/// `FOUNDRY_PROFILE=cambrian forge test` for fast iteration and
/// `FOUNDRY_PROFILE=cambrian_night forge test` for overnight stress
/// without writing a single line of toml.
const CAMBRIAN_PROFILE_DEFAULTS: &[(&str, u32, u32, u32)] = &[
    // (name, fuzz_runs, invariant_runs, invariant_depth)
    ("cambrian", 100, 50, 50),
    ("cambrian_night", 10_000, 5_000, 250),
];

pub fn generate_foundry_toml(
    config: Option<&crate::project::FoundryConfig>,
    fuzz: Option<&crate::project::FuzzConfig>,
    invariant: Option<&crate::project::InvariantConfig>,
) -> String {
    let solc_version = config
        .and_then(|c| c.solc_version.as_deref())
        .unwrap_or("0.8.24");
    let evm_version = config
        .and_then(|c| c.evm_version.as_deref())
        .unwrap_or("prague");
    // via-IR with the optimizer by default: generated routes can keep more
    // values live than the legacy pipeline's 16 reachable stack slots, and
    // only via-IR with the optimizer moves them to memory (the generated
    // assembly is marked memory-safe for it). A project can still opt out.
    let optimizer = config.and_then(|c| c.optimizer).unwrap_or(true);
    let optimizer_runs = config.and_then(|c| c.optimizer_runs).unwrap_or(200);
    let via_ir = config.and_then(|c| c.via_ir).unwrap_or(true);
    // Phase Library-4: serialise `foundry.remappings = [...]` into the
    // foundry.toml `remappings = [...]` array. Mirrored into every
    // tiered profile so `FOUNDRY_PROFILE=cambrian forge test` sees the
    // same library paths as the default profile.
    let remappings_lit = config
        .and_then(|c| c.remappings.as_ref())
        .map(|r| {
            let items: Vec<String> = r
                .iter()
                .map(|s| format!("\"{}\"", s.replace('"', "\\\"")))
                .collect();
            format!("remappings = [{}]\n", items.join(", "))
        })
        .unwrap_or_default();
    let fuzz_runs = config
        .and_then(|c| c.fuzz_runs)
        .or_else(|| fuzz.map(|f| f.runs))
        .unwrap_or(256);
    let fuzz_seed_line = fuzz
        .and_then(|f| {
            if f.seed != 0 {
                Some(format!("seed = \"0x{:x}\"\n", f.seed))
            } else {
                None
            }
        })
        .unwrap_or_default();
    let max_local_rejects_line = fuzz
        .map(|f| format!("max_test_rejects = {}\n", f.max_local_rejects))
        .unwrap_or_default();
    let invariant_section = invariant
        .map(|i| {
            let seed_line = if i.seed != 0 {
                format!("seed = \"0x{:x}\"\n", i.seed)
            } else {
                String::new()
            };
            format!(
                "\n[profile.default.invariant]\nruns = {}\ndepth = {}\nfail_on_revert = {}\n{}",
                i.runs, i.depth, i.fail_on_revert, seed_line,
            )
        })
        .unwrap_or_default();

    let mut tiered = String::new();
    for &(name, default_fuzz, default_inv, default_depth) in CAMBRIAN_PROFILE_DEFAULTS {
        let user_tuning = config
            .and_then(|c| c.profiles.as_ref())
            .and_then(|m| m.get(name));
        let p_fuzz = user_tuning
            .and_then(|t| t.fuzz_runs)
            .unwrap_or(default_fuzz);
        let p_inv_runs = user_tuning
            .and_then(|t| t.invariant_runs)
            .unwrap_or(default_inv);
        let p_inv_depth = user_tuning
            .and_then(|t| t.invariant_depth)
            .unwrap_or(default_depth);
        let p_fail = user_tuning
            .and_then(|t| t.fail_on_revert)
            .or_else(|| invariant.map(|i| i.fail_on_revert))
            .unwrap_or(false);
        tiered.push_str(&format!(
            "\n[profile.{name}]\nsrc = \"src\"\nout = \"out\"\nlibs = [\"lib\"]\n\
             solc_version = \"{solc_version}\"\n\
             evm_version = \"{evm_version}\"\n\
             optimizer = {optimizer}\noptimizer_runs = {optimizer_runs}\nvia_ir = {via_ir}\n\
             {remappings_lit}\
             \n[profile.{name}.fuzz]\nruns = {p_fuzz}\n\
             \n[profile.{name}.invariant]\nruns = {p_inv_runs}\ndepth = {p_inv_depth}\nfail_on_revert = {p_fail}\n",
        ));
    }

    // `FOUNDRY_PROFILE=deploy forge build --sizes`: the build a deployment
    // uses, with the optimizer on whatever `foundry.optimizer` says. It halves
    // creation code, which keeps the factory's initcode (every entity's
    // creation code, P4 / C14) under EIP-3860 for larger projects.
    let deploy = format!(
        "\n[profile.deploy]\nsrc = \"src\"\nout = \"out\"\nlibs = [\"lib\"]\n\
         solc_version = \"{solc_version}\"\n\
         evm_version = \"{evm_version}\"\n\
         optimizer = true\noptimizer_runs = {optimizer_runs}\nvia_ir = {via_ir}\n\
         {remappings_lit}",
    );

    format!(
        r#"[profile.default]
src = "src"
out = "out"
libs = ["lib"]
solc_version = "{solc_version}"
evm_version = "{evm_version}"
optimizer = {optimizer}
optimizer_runs = {optimizer_runs}
via_ir = {via_ir}
{remappings_lit}
[profile.default.fuzz]
runs = {fuzz_runs}
{fuzz_seed_line}{max_local_rejects_line}{invariant_section}{tiered}{deploy}"#
    )
}

/// `forge install` args that copy forge-std as plain files, not a git submodule.
///
/// Default `forge install` (Foundry 1.7) runs `git submodule add`, which
/// force-stages a mode-160000 gitlink in the parent Cambrian repo even when
/// the path is gitignored. Do not add `--root .`: Foundry still walks up to
/// this checkout and errors with "Library directory is not relative to the
/// repository root".
pub const FORGE_STD_INSTALL_ARGS: &[&str] = &["install", "foundry-rs/forge-std", "--no-git"];

/// Test-harness install args: same as [`FORGE_STD_INSTALL_ARGS`] but pinned to a
/// tag (`v1.9.7` = `77041d2c`) so forge runs do not drift with forge-std `master`.
/// Generated `setup.sh` keeps the unpinned form.
pub const FORGE_STD_TEST_INSTALL_ARGS: &[&str] =
    &["install", "foundry-rs/forge-std@v1.9.7", "--no-git"];

/// Install forge-std (pinned, [`FORGE_STD_TEST_INSTALL_ARGS`]) under
/// `out_dir/lib/forge-std` without touching `.gitmodules`.
///
/// `cargo test` runs many of these at once. Parallel `git clone`s of the same
/// repo get connection resets, so installs take a cross-process directory lock
/// and retry a partial tree.
pub fn install_forge_std(out_dir: &Path) -> Result<(), String> {
    if out_dir.join("lib/forge-std").is_dir() {
        return Ok(());
    }
    let _lock = ForgeStdInstallLock::acquire();
    let mut last = String::from("forge install forge-std failed");
    for attempt in 0..4 {
        if attempt > 0 {
            let _ = std::fs::remove_dir_all(out_dir.join("lib/forge-std"));
            std::thread::sleep(std::time::Duration::from_millis(250 * attempt));
        }
        let output = Command::new("forge")
            .args(FORGE_STD_TEST_INSTALL_ARGS)
            .current_dir(out_dir)
            .output()
            .map_err(|e| format!("forge install: {e}"))?;
        if output.status.success() {
            return Ok(());
        }
        let stderr = String::from_utf8_lossy(&output.stderr);
        let stdout = String::from_utf8_lossy(&output.stdout);
        last = format!("forge install forge-std failed:\n{stdout}{stderr}");
    }
    Err(last)
}

/// `mkdir` lock in the temp dir. Drop removes it. A crashed holder is stolen
/// after two minutes so a later test is not stuck.
struct ForgeStdInstallLock {
    path: Option<PathBuf>,
}

impl ForgeStdInstallLock {
    fn acquire() -> Self {
        let path = std::env::temp_dir().join("cambrian-forge-std-install.lock");
        for _ in 0..240 {
            match std::fs::create_dir(&path) {
                Ok(()) => return Self { path: Some(path) },
                Err(_) => {
                    if let Ok(meta) = std::fs::metadata(&path) {
                        if meta
                            .modified()
                            .ok()
                            .and_then(|t| t.elapsed().ok())
                            .is_some_and(|age| age.as_secs() > 120)
                        {
                            let _ = std::fs::remove_dir(&path);
                            continue;
                        }
                    }
                    std::thread::sleep(std::time::Duration::from_millis(100));
                }
            }
        }
        Self { path: None }
    }
}

impl Drop for ForgeStdInstallLock {
    fn drop(&mut self) {
        if let Some(path) = &self.path {
            let _ = std::fs::remove_dir(path);
        }
    }
}

pub fn generate_setup_sh() -> String {
    format!(
        r#"#!/usr/bin/env bash
set -euo pipefail

if [ ! -d "lib/forge-std" ]; then
    forge {}
fi

cat <<'EOM'
Setup complete.

Run the default suite:
    forge test

Run with the tiered Cambrian profiles:
    FOUNDRY_PROFILE=cambrian       forge test    # cheap CI cycle
    FOUNDRY_PROFILE=cambrian_night forge test    # overnight stress
EOM
"#,
        FORGE_STD_INSTALL_ARGS.join(" ")
    )
}

fn gen_test_contract(
    entity: &Entity,
    tests: &[&TestDecl],
    fuzzes: &[&FuzzDecl],
    program: &Program,
    deterministic: bool,
    project_name: Option<&str>,
    _extra_entities: &[&Entity],
) -> String {
    let mut out = String::new();
    let det_factory = project_name.is_some();
    let project_name = project_name.unwrap_or("project");

    out.push_str("// SPDX-License-Identifier: UNLICENSED\n");
    out.push_str("pragma solidity ^0.8.24;\n\n");
    out.push_str("import \"forge-std/Test.sol\";\n");
    let observes_effects = tests.iter().map(|t| &t.body).chain(fuzzes.iter().map(|f| &f.body))
        .any(|b| b.iter().any(|s| matches!(s, TestStep::ExpectEffects { .. })));
    if observes_effects {
        out.push_str("import {VmSafe} from \"forge-std/Vm.sol\";\n");
    }
    if det_factory {
        emit_deterministic_project_import(project_name, &mut out);
    }
    out.push_str(&format!("import \"../src/{}.sol\";\n", entity.name));

    for e in program.entities.iter().filter(|e| e.name != entity.name) {
        let names_entity = |step: &TestStep| matches!(
            step,
            TestStep::SetRegistry { entity_name, .. } | TestStep::DeployPeer { entity: entity_name, .. }
                if entity_name == &e.name
        );
        let referenced = tests.iter().any(|t| t.body.iter().any(names_entity))
            || fuzzes.iter().any(|f| f.body.iter().any(names_entity));
        if referenced {
            out.push_str(&format!("import \"../src/{}.sol\";\n", e.name));
        }
    }

    out.push_str(&format!("contract {}Test is Test {{\n", entity.name));

    let var_name = entity_var_name(&entity.name);
    out.push_str(&format!("    {} internal {};\n", entity.name, var_name));
    if det_factory {
        emit_cambrian_factory_field(&mut out);
    }
    gen_entity_test_constants(entity, &mut out);
    out.push_str(PEER_FIELDS_MARKER);
    PEER_FIELDS.with(|f| *f.borrow_mut() = Some(Vec::new()));

    let has_identity_pins = tests.iter().map(|t| &t.init_state)
        .chain(fuzzes.iter().map(|f| &f.init_state))
        .any(|pins| pins.iter().any(|(name, _)| entity.members.iter()
            .any(|member| member.is_identity && member.name == *name)));
    let ctor_harness = if det_factory && !has_identity_pins {
        try_hoist_ctor_harness(entity, tests, fuzzes, deterministic)
    } else {
        None
    };
    // Identity pins keep `setUp` from deploying: each body then deploys its
    // own instance with the pinned identity.
    let setup_deploys = ctor_harness.is_some()
        || (!has_identity_pins
            && !suite_deploys_via_constructor(entity, tests, fuzzes)
            && !suite_deploys_host_via_peer(entity, tests, fuzzes));
    let setup_live = det_factory
        && (ctor_harness.is_some()
            || (!has_identity_pins
                && !suite_deploys_via_constructor(entity, tests, fuzzes)
                && !suite_deploys_host_via_peer(entity, tests, fuzzes)));
    // `setUp` skips the default instance when some bodies deploy their own;
    // the other bodies still need one before they seed state or call.
    let needs_default_deploy = |steps: &[TestStep], seeds_state: bool| {
        det_factory && !setup_deploys && body_uses_default_instance(entity, steps, seeds_state)
    };

    out.push_str("    function setUp() public {\n");
    if det_factory {
        // BUG-U4 U4-4: deploy through the real CambrianFactory (production path).
        emit_cambrian_factory_new(&mut out);
        if let Some(h) = &ctor_harness {
            let mut deploy_args = identity_deploy_args_default(entity);
            if !h.init_args.is_empty() {
                deploy_args.extend(h.init_args.split(", ").map(str::to_string));
            }
            emit_factory_deploy_entity(&entity.name, &var_name, &deploy_args, &mut out);
            if let Some(sender) = &h.prank_sender {
                gen_msg_sender_start_prank(sender, &mut out);
            }
        } else if !has_identity_pins && !suite_deploys_via_constructor(entity, tests, fuzzes)
            && !suite_deploys_host_via_peer(entity, tests, fuzzes)
        {
            // View-only / route tests with no per-body `call constructor` still
            // need a CREATE2 instance (BUG-U4 U4-4). Suites where every test
            // deploys its own args keep `setUp` factory-only (stdlib ERC20).
            // Skip when tests `deploy` the host entity as a peer (LG-013 / U8):
            // identity-less CREATE2 slots collide if setUp also deploys a default.
            let deploy_args = factory_deploy_args_default(entity);
            emit_factory_deploy_entity(&entity.name, &var_name, &deploy_args, &mut out);
        }
    }
    out.push_str("    }\n");

    // Two sources can sanitize to one function name (`"a b"` and `"a_b"`, a
    // test and a property of one name): each keeps a distinct one.
    let test_fns = super::solidity::core::checked::distinct_names(
        &[],
        tests.iter().map(|t| test_fn_base(&t.name, t.tag.as_deref())),
    );
    let fuzz_fns = super::solidity::core::checked::distinct_names(
        &[],
        fuzzes.iter().map(|f| test_fn_base(&f.name, f.tag.as_deref())),
    );
    for (test, fn_name) in tests.iter().zip(&test_fns) {
        out.push('\n');
        out.push_str(&gen_test_fn(
            entity,
            test,
            fn_name,
            program,
            &var_name,
            deterministic,
            det_factory,
            ctor_harness.as_ref(),
            needs_default_deploy(&test.body, pins_seed_storage(entity, &test.init_state)),
            setup_live,
        ));
    }

    for (fuzz, fn_name) in fuzzes.iter().zip(&fuzz_fns) {
        out.push('\n');
        out.push_str(&gen_fuzz_fn(
            entity,
            fuzz,
            fn_name,
            program,
            &var_name,
            deterministic,
            det_factory,
            ctor_harness.as_ref(),
            needs_default_deploy(&fuzz.body, pins_seed_storage(entity, &fuzz.init_state)),
            setup_live,
        ));
    }

    let fields: String = PEER_FIELDS
        .with(|f| f.borrow_mut().take())
        .unwrap_or_default()
        .iter()
        .map(|(ty, name)| format!("    {ty} internal {name};\n"))
        .collect();
    let out = out.replacen(PEER_FIELDS_MARKER, &fields, 1);
    let mut out = out;
    out.push_str("}\n");
    out
}

/// Where a test contract's peer-handle fields go, filled once its bodies are
/// generated.
const PEER_FIELDS_MARKER: &str = "    //__CAM_PEER_FIELDS__\n";

/// The call context a test step's expressions read (LANGUAGE.md, "Test call
/// context"): the caller of the next subject call, and the subject's address.
/// Before the subject is deployed, its address is the factory's prediction.
fn test_step_context(
    entity: &Entity,
    subject_var: &str,
    subject_live: bool,
    init_state: &[(String, Expr)],
    active_msg_prank: Option<&str>,
    ctor_harness: Option<&CtorHarness>,
    msg_value: Option<&str>,
) -> super::solidity::core::expr::TestCallContextGuard {
    let sender = active_msg_prank
        .or(ctor_harness.and_then(|h| h.prank_sender.as_deref()))
        .unwrap_or("address(this)")
        .to_string();
    let subject = if subject_live {
        format!("address({subject_var})")
    } else {
        format_factory_predict_call(&entity.name, &identity_ctor_args_sol(entity, init_state, &[], None))
    };
    super::solidity::core::expr::scoped_test_call_context(Some(
        super::solidity::core::expr::TestCallContext { sender, subject, value: msg_value.map(str::to_owned) },
    ))
}

/// The handler function of each action of a multi-instance invariant:
/// `<instance>_<route>`, kept distinct (`a.b_c` and `a_b.c` both spell
/// `a_b_c`).
fn multi_action_wrapper_names(inv: &InvariantDecl) -> Vec<String> {
    super::solidity::core::checked::distinct_names(
        &[],
        inv.actions.iter().map(|a| format!("{}_{}", a.instance, a.route)),
    )
}

/// The function name of a test or fuzz block, before the contract makes it
/// distinct: the sanitized name, then the sanitized tag.
fn test_fn_base(name: &str, tag: Option<&str>) -> String {
    match tag {
        Some(t) => format!("{}_{}", sanitize_test_name(name), sanitize_tag_for_fn(t)),
        None => sanitize_test_name(name),
    }
}

fn gen_test_fn(
    entity: &Entity,
    test: &TestDecl,
    fn_name: &str,
    program: &Program,
    var_name: &str,
    deterministic: bool,
    factory_deploy: bool,
    ctor_harness: Option<&CtorHarness>,
    default_deploy: bool,
    setup_live: bool,
) -> String {
    let mut peers: PeerMap = PeerMap::new();
    // `deploy x = <entity under test>(...)` rebinds the subject: from that
    // step on, unqualified `call` and `expect state` address the instance
    // the test wired itself, not the default-seeded one from `setUp()`.
    // Without this an `expect state` after such a deploy would read the
    // wrong contract and pass for the wrong reason.
    let mut subject_var: String = var_name.to_string();
    let mut ret_cnt = RetCounter::new();
    let _spec = SpecActiveGuard::begin(format!("test \"{}\"", test.name), &entity.name, var_name, &[], &test.body);
    let _addresses = AddressChecksGuard::begin(&entity.name, factory_deploy);
    let _origin = TestOriginScope::begin();
    let mut out = String::new();
    if let Some(tag) = &test.tag {
        out.push_str(&format!("    /// @dev tag: {}\n", tag));
    }
    out.push_str(&format!("    function test_{}() public {{\n", fn_name));

    // Pins that need statements (an identity array) are printed once, here,
    // before the call context predicts the subject's address from them.
    for (_, v) in &test.init_state {
        prehost(v, &mut out);
    }
    if crate::analysis::scenario_addresses::subject_precedes_body(&entity.name, &test.body) {
        emit_address_checks(&entity.name, &identity_ctor_args_sol(entity, &test.init_state, &[], None), &mut out);
    }
    let prologue_context = test_step_context(
        entity,
        var_name,
        setup_live || default_deploy,
        &test.init_state,
        None,
        ctor_harness,
        None,
    );
    if default_deploy {
        emit_factory_deploy_entity(&entity.name, var_name, &factory_deploy_args_with_pins(entity, &test.init_state), &mut out);
    }
    if !test.init_state.is_empty() {
        gen_state_init(entity, &test.init_state, var_name, program, &mut out);
    }

    let mut pending_skip_from = test.skip_from;

    let body = &test.body;
    let mut lets: std::collections::HashMap<String, String> = std::collections::HashMap::new();
    let mut let_exprs: std::collections::HashMap<String, Expr> = std::collections::HashMap::new();
    let mut let_types: HashMap<String, String> = HashMap::new();
    let mut pending_msg_value: Option<String> = None;
    let mut active_msg_prank: Option<String> = None;
    drop(prologue_context);
    let mut subject_initialized = false;
    let mut mapping_pins_emitted = false;
    let mut subject_pins: Vec<(String, Expr)> = test.init_state.clone();
    let mut i = 0;
    let mut call_scope: Option<usize> = None;
    while i < body.len() {
        close_step_scope(&mut out, &mut call_scope);
        if matches!(body[i], TestStep::Call { .. }) {
            call_scope = Some(out.len());
        }
        let _context = test_step_context(
            entity,
            &subject_var,
            setup_live || default_deploy || subject_initialized || subject_var != var_name,
            &test.init_state,
            active_msg_prank.as_deref(),
            ctor_harness,
            pending_msg_value.as_deref(),
        );
        for e in step_pre_exprs(&body[i]) {
            prehost(e, &mut out);
        }
        match &body[i] {
            TestStep::SetContext { namespace, fields } => {
                gen_context_block(
                    namespace,
                    fields,
                    entity,
                    var_name,
                    Some(&let_types),
                    value_local(body, i, &let_types),
                    &mut pending_msg_value,
                    &mut active_msg_prank,
                    &mut out,
                );
                i += 1;
            }
            TestStep::SetRegistry { entity_name, .. } => {
                out.push_str(&format!(
                    "        // registry {} -- skipped (TVM-specific)\n",
                    entity_name
                ));
                i += 1;
            }
            TestStep::Let { name, ty, value } => {
                let decl_ty = ty.clone();
                let sol_ty = gen_let_binding(entity, name, decl_ty.as_ref(), value, &mut out);
                let_types.insert(name.clone(), sol_ty);
                let_exprs.insert(name.clone(), value.clone());
                lets.insert(name.clone(), let_text(name, value));
                i += 1;
            }
            TestStep::DeployPeer { binding, entity: peer_name, args, init_state } => {
                let assertions = collect_post_call_assertions(body, i + 1);
                match program.entities.iter().find(|e| &e.name == peer_name) {
                    Some(peer_entity) => {
                        gen_deploy_peer(
                            peer_entity,
                            binding,
                            args,
                            init_state,
                            program,
                            &mut peers,
                            active_msg_prank.as_deref(),
                            assertions.iter().find_map(|a| if let PostCallAssert::Throw(r) = a { Some(r) } else { None }),
                            i,
                            &let_types,
                            pending_msg_value.take().as_deref(),
                            &mut out,
                        );
                        // A deploy expected to fail creates no instance: the
                        // subject stays the one before it.
                        let failed = assertions.iter().any(|a| matches!(a, PostCallAssert::Throw(_)));
                        if peer_entity.name == entity.name && !failed {
                            subject_initialized = true;
                            // A later init call expecting `Create2Occupied`
                            // deploys at this instance's identity.
                            subject_pins = init_state.clone();
                            if let Some(p) = peers.get(binding) {
                                subject_var = p.var.clone();
                            }
                        }
                        if let Some(p) = peers.get(binding).filter(|_| !failed) {
                            let (var, is_subject) = (p.var.clone(), peer_entity.name == entity.name);
                            spec_frame_update(|a| {
                                a.names.insert(binding.clone(), vec![format!("address({var})")]);
                                a.instances.insert(binding.clone(), var.clone());
                                if is_subject {
                                    a.subject = var;
                                }
                            });
                        }
                    }
                    // Validator T24 rejects this; the comment keeps the
                    // generated file readable if it ever slips through.
                    None => out.push_str(&format!(
                        "        // deploy {} = {}(...): entity not found\n",
                        binding, peer_name
                    )),
                }
                gen_post_deploy_assertions(
                    &assertions,
                    program,
                    entity,
                    &subject_var,
                    &test.name,
                    ret_cnt.current(),
                    &let_types,
                    &mut out,
                );
                i = i + 1 + assertions.len();
            }
            TestStep::Call { target, route, args } => {
                if !mapping_pins_emitted && !test.init_state.is_empty() {
                    gen_mapping_pin_init(
                        entity,
                        &test.init_state,
                        var_name,
                        program,
                        &let_types,
                        &mut out,
                    );
                    mapping_pins_emitted = true;
                }
                // A qualified call retargets the callee only: `expect state`
                // stays bound to the entity under test, which is what
                // `for <Entity>` in the header promises.
                let (call_entity, call_var) = match target {
                    Some(binding) => match peers.get(binding) {
                        Some(p) => (p.entity, p.var.clone()),
                        None => (entity, var_name.to_string()),
                    },
                    None => (entity, subject_var.clone()),
                };
                let assertions = collect_post_call_assertions(body, i + 1);
                if call_entity.name == entity.name
                    && is_init_route_call(call_entity, route)
                    && ctor_harness.is_some()
                {
                    let h = ctor_harness.unwrap();
                    if hoisted_subject_init_call_should_elide(
                        entity,
                        h,
                        call_var.as_str(),
                        var_name,
                        route,
                        args,
                        body,
                        i,
                        &lets,
                        &let_exprs,
                        active_msg_prank.as_deref(),
                    ) {
                        emit_init_state_assertions(
                            &assertions,
                            program,
                            entity,
                            route,
                            &subject_var,
                            &test.name,
                            ret_cnt.current(),
                            &let_types,
                            &mut out,
                        );
                        subject_initialized = true;
                        i += 1 + assertions.len();
                        if let Some(TestStep::SetContext { namespace, fields }) = body.get(i) {
                            if should_skip_hoisted_msg(ctor_harness, namespace, fields, entity, &lets)
                            {
                                i += 1;
                            }
                        }
                        continue;
                    }
                }
                let call_var = call_var.as_str();
                let has_throw = assertions
                    .iter()
                    .any(|a| matches!(a, PostCallAssert::Throw(_)));
                let has_return = post_call_needs_return(&assertions);
                let has_effects = assertions
                    .iter()
                    .any(|a| matches!(a, PostCallAssert::Effects(_)));
                let subject_init =
                    call_entity.name == entity.name && is_init_route_call(call_entity, route);
                let init_override = if subject_init {
                    subject_init_call_lowering(
                        entity,
                        ctor_harness.is_some(),
                        subject_initialized,
                        &assertions,
                    )
                } else {
                    None
                };
                let prank_restore = active_msg_prank
                    .as_deref()
                    .or(ctor_harness.and_then(|h| h.prank_sender.as_deref()));
                let bound_args;
                let args: &[Expr] = if has_throw {
                    bound_args = bind_init_args_before_expect_revert(
                        call_entity, route, args, i, &let_types, &mut out,
                    );
                    &bound_args
                } else {
                    args
                };
                // An init call expecting `Create2Occupied` after a deploy of the subject
                // targets that instance's identity; any other deploys at the body's own.
                let occupied = assertions.iter().any(|a| {
                    matches!(a, PostCallAssert::Throw(r) if r.is_code(crate::platform_throw::CREATE2_OCCUPIED))
                });
                let pins: &[(String, Expr)] = match target {
                    None if occupied => &subject_pins,
                    None => &test.init_state,
                    Some(_) => &[],
                };
                let bound_pins;
                let pins: &[(String, Expr)] = if has_throw && subject_init {
                    bound_pins = bind_identity_pins_before_expect_revert(
                        entity, pins, i, &let_types, &mut out,
                    );
                    &bound_pins
                } else {
                    pins
                };

                // Funding first: its condition may call (`predict*()`), and
                // `expectRevert` binds to the next call.
                if let Some(value) = pending_msg_value.as_deref() {
                    let payer = if subject_init {
                        active_msg_prank.as_deref().unwrap_or("address(this)")
                    } else if pending_skip_from && active_msg_prank.is_none() {
                        "address(1)"
                    } else {
                        prank_restore.unwrap_or("address(this)")
                    };
                    out.push_str(&format!(
                        "        if ({payer}.balance < {value}) vm.deal({payer}, {value});\n"
                    ));
                }
                if let Some(PostCallAssert::Throw(revert)) =
                    assertions.iter().find(|a| matches!(a, PostCallAssert::Throw(_)))
                {
                    gen_expect_revert(program, call_entity, revert, i, &let_types, &mut out);
                }
                if std::mem::take(&mut pending_skip_from) && active_msg_prank.is_none() {
                    out.push_str("        // skip from: prank as address(1) to pass from-check\n");
                    out.push_str("        vm.prank(address(1));\n");
                }
                if has_effects {
                    out.push_str("        vm.startStateDiffRecording();\n");
                }
                gen_call(
                    call_entity,
                    route,
                    args,
                    call_var,
                    has_return,
                    &test.name,
                    deterministic,
                    factory_deploy,
                    ctor_harness.is_some(),
                    &mut ret_cnt,
                    Some(&let_types),
                    pending_msg_value.as_deref(),
                    init_override,
                    prank_restore,
                    pins,
                    has_throw,
                    &mut out,
                );
                pending_msg_value = None;
                if subject_init && !has_throw {
                    subject_initialized = true;
                }
                let effects = assertions.iter().filter_map(|a| match a {
                    PostCallAssert::Effects(elements) => Some(elements),
                    _ => None,
                });
                for (nth, elements) in effects.enumerate() {
                    gen_effect_observation(program, entity, elements, call_var, has_throw, i, nth, &let_types, &mut out);
                }

                for a in &assertions {
                    match a {
                        PostCallAssert::Return(value) => {
                            gen_expect_return(
                                call_entity,
                                &PendingReturn::Scalar(value.clone()),
                                route,
                                program,
                                &test.name,
                                ret_cnt.current(),
                                Some(&let_types),
                                &mut out,
                            );
                        }
                        PostCallAssert::ReturnTuple(values) => {
                            gen_expect_return(
                                call_entity,
                                &PendingReturn::Tuple(values.clone()),
                                route,
                                program,
                                &test.name,
                                ret_cnt.current(),
                                Some(&let_types),
                                &mut out,
                            );
                        }
                        PostCallAssert::ReturnLens(path, value) => {
                            gen_expect_return(
                                call_entity,
                                &PendingReturn::Lens(path.clone(), value.clone()),
                                route,
                                program,
                                &test.name,
                                ret_cnt.current(),
                                Some(&let_types),
                                &mut out,
                            );
                        }
                        PostCallAssert::State(fields) => {
                            gen_expect_state(entity, fields, &subject_var, &test.name, Some(&let_types), &mut out);
                        }
                        PostCallAssert::Effects(_) => {}
                        PostCallAssert::Pred(cond) => {
                            gen_expect_pred(cond, &test.name, &mut out);
                        }
                        PostCallAssert::Throw(_) => {}
                    }
                }

                i = i + 1 + assertions.len();
            }
            TestStep::ExpectEmit { event_name, args } => {
                gen_expect_emit(entity, program, event_name, args, Some(&let_types), &mut out);
                i += 1;
            }
            TestStep::ExpectState { fields } => {
                gen_expect_state(entity, fields, &subject_var, &test.name, Some(&let_types), &mut out);
                i += 1;
            }
            TestStep::ExpectThrow { .. }
            | TestStep::ExpectReturn { .. }
            | TestStep::ExpectReturnTuple { .. }
            | TestStep::ExpectReturnLens { .. }
            | TestStep::ExpectPred { .. }
            | TestStep::ExpectEffects { .. } => {
                emit_unbound_expect(&test.name, &mut out);
                i += 1;
            }
            TestStep::Assume { .. } | TestStep::Bound { .. } => {
                i += 1;
            }
            TestStep::SkipIf { .. } | TestStep::AdvanceTime { .. } => {
                // Invariant-action-only steps; ignored in regular `test`
                // bodies. Validator T15/T16 catches misuse.
                i += 1;
            }
        }
    }
    close_step_scope(&mut out, &mut call_scope);

    if !peers.is_empty() {
        let bindings: Vec<String> = peers.keys().cloned().collect();
        out = drop_unused_peer_addresses(&out, &bindings);
    }
    out.push_str("        vm.stopPrank();\n");
    out.push_str("    }\n");
    out
}

fn expr_idents_for_assume_hoist(expr: &Expr, out: &mut HashSet<String>) {
    match &expr.kind {
        ExprKind::Ident(name) => {
            out.insert(name.clone());
        }
        ExprKind::BinOp(l, _, r) | ExprKind::Range(l, r) => {
            expr_idents_for_assume_hoist(l, out);
            expr_idents_for_assume_hoist(r, out);
        }
        ExprKind::UnaryOp(_, e) | ExprKind::FieldAccess(e, _) | ExprKind::Cast(e, _) | ExprKind::Some(e) => {
            expr_idents_for_assume_hoist(e, out);
        }
        ExprKind::If(cond, t, e) => {
            expr_idents_for_assume_hoist(cond, out);
            expr_idents_for_assume_hoist(t, out);
            if let Some(el) = e {
                expr_idents_for_assume_hoist(el, out);
            }
        }
        ExprKind::MethodCall(b, _, args) => {
            expr_idents_for_assume_hoist(b, out);
            for a in args {
                expr_idents_for_assume_hoist(a, out);
            }
        }
        ExprKind::FnCall(_, args) | ExprKind::MacroRef(_, args) => {
            for a in args {
                expr_idents_for_assume_hoist(a, out);
            }
        }
        ExprKind::Index(b, k) => {
            expr_idents_for_assume_hoist(b, out);
            expr_idents_for_assume_hoist(k, out);
        }
        _ => {}
    }
}

/// The call context for `expr`, a precondition (or a `let` one reads) of step
/// `at` printed before the body: `msg::value` is the value pending at that step.
fn pending_value_context(
    body: &[TestStep],
    at: usize,
    expr: &Expr,
    entity: &Entity,
) -> Option<super::solidity::core::expr::TestCallContextGuard> {
    use crate::platform_throw::{pending_value, reads_value, PendingValue};
    if !reads_value(expr) {
        return None;
    }
    let PendingValue::Set(i, value) = pending_value(body, at) else { return None };
    let text = {
        let _value = pending_value_context(body, i, value, entity);
        gen_expr_test(value, entity)?
    };
    let mut context = super::solidity::core::expr::current_test_call_context()?;
    context.value = Some(text);
    Some(super::solidity::core::expr::scoped_test_call_context(Some(context)))
}

/// The local that keeps a `msg { value }` step's value as it was when the step
/// ran ([`crate::platform_throw::value_is_bound`]). A literal, a `let` or a
/// parameter cannot change and needs none.
fn value_local(body: &[TestStep], at: usize, let_types: &HashMap<String, String>) -> Option<String> {
    let TestStep::SetContext { namespace, fields } = &body[at] else { return None };
    let value = crate::platform_throw::set_value(fields).filter(|_| namespace == "msg")?;
    let constant = match &value.kind {
        ExprKind::IntLiteral(_) => true,
        ExprKind::Ident(name) => let_types.contains_key(name),
        _ => false,
    };
    (!constant && crate::platform_throw::value_is_bound(body, at)).then(|| format!("__cam_value_{at}"))
}

/// LG-F05 (EVM): hoist only `let` bindings referenced by `assume` steps so
/// preconditions like `to != deployer` compile, without evaluating unrelated
/// leading lets (e.g. `amount - 1`) before `vm.assume` rejects bad fuzz inputs.
fn lets_to_hoist_before_assumes(body: &[TestStep]) -> HashSet<String> {
    let let_names: HashSet<String> = body
        .iter()
        .filter_map(|step| {
            if let TestStep::Let { name, .. } = step {
                Some(name.clone())
            } else {
                None
            }
        })
        .collect();
    if let_names.is_empty() {
        return HashSet::new();
    }
    // A `msg::value` read depends on the value pending at the read.
    let idents_at = |at: usize, expr: &Expr| {
        let mut refs = HashSet::new();
        for e in crate::platform_throw::with_pending_values(body, at, expr) {
            expr_idents_for_assume_hoist(e, &mut refs);
        }
        refs
    };
    let mut needed: HashSet<String> = HashSet::new();
    for (at, step) in body.iter().enumerate() {
        if let TestStep::Assume { cond } = step {
            let mut refs = idents_at(at, cond);
            refs.retain(|n| let_names.contains(n));
            needed.extend(refs);
        }
    }
    let mut changed = true;
    while changed {
        changed = false;
        for name in needed.clone() {
            if let Some((at, TestStep::Let { value, .. })) = body.iter().enumerate().find(|(_, s)| {
                matches!(s, TestStep::Let { name: n, .. } if n == &name)
            }) {
                let mut deps = idents_at(at, value);
                deps.retain(|d| let_names.contains(d));
                for dep in deps {
                    if needed.insert(dep) {
                        changed = true;
                    }
                }
            }
        }
    }
    needed
}

/// The record type `ty` names (through aliases), when it holds a unit enum
/// directly or in a nested record: the flattened parameters (`name`,
/// Solidity type) and the expression rebuilding the record from them.
fn record_enum_adapter(
    entity: &Entity,
    program: &Program,
    ty: &Type,
    prefix: &str,
    depth: usize,
) -> Option<(Vec<(String, String)>, String)> {
    if depth > 8 {
        return None;
    }
    let ctx = super::solidity::active_ctx();
    let mut ty = ty.clone();
    for _ in 0..8 {
        let Type::Simple(n) = &ty else { break };
        match entity.type_aliases.iter().chain(&program.type_aliases).find(|a| &a.name == n) {
            Some(a) => ty = a.ty.clone(),
            None => break,
        }
    }
    let Type::Simple(name) = &ty else { return None };
    // The record's fields name types in the scope that declares it.
    let entity = declaring_scope(entity, name, &ctx);
    let rec = entity.records.iter().find(|r| &r.name == name).cloned()?;
    let unit_enum = |t: &Type| -> Option<(String, usize)> {
        let mut t = t.clone();
        for _ in 0..8 {
            let Type::Simple(n) = &t else { break };
            match entity.type_aliases.iter().chain(&program.type_aliases).find(|a| &a.name == n) {
                Some(a) => t = a.ty.clone(),
                None => break,
            }
        }
        let Type::Simple(n) = &t else { return None };
        let scope = declaring_scope(entity, n, &ctx);
        let decl = scope.enums.iter().find(|e| &e.name == n)?;
        if super::solidity::core::state::is_payload_enum(decl) {
            return None;
        }
        Some((format!("{}{n}", harness_qualifier(scope)), decl.variants.len()))
    };
    let mut params = Vec::new();
    let mut inits = Vec::new();
    let mut any = false;
    for f in &rec.fields {
        let flat = format!("{prefix}__{}", f.name);
        let field = super::solidity::core::types::sol_field_ident(&f.name);
        if let Some((enum_name, n)) = unit_enum(&f.ty) {
            any = true;
            params.push((flat.clone(), "uint8".to_owned()));
            inits.push(format!("{field}: {enum_name}(uint8(bound(uint256({flat}), 0, {})))", n.saturating_sub(1)));
        } else if let Some((sub, build)) = record_enum_adapter(entity, program, &f.ty, &flat, depth + 1) {
            any = true;
            params.extend(sub);
            inits.push(format!("{field}: {build}"));
        } else {
            let t = harness_sol_type(entity, &f.ty, true);
            params.push((flat.clone(), t));
            inits.push(format!("{field}: {flat}"));
        }
    }
    if !any {
        return None;
    }
    let rec_name = format!("{}{}", harness_qualifier(entity), rec.name);
    Some((params, format!("{rec_name}({{{}}})", inits.join(", "))))
}

fn gen_fuzz_fn(
    entity: &Entity,
    fuzz: &FuzzDecl,
    fn_name: &str,
    program: &Program,
    var_name: &str,
    deterministic: bool,
    factory_deploy: bool,
    ctor_harness: Option<&CtorHarness>,
    default_deploy: bool,
    setup_live: bool,
) -> String {
    let mut ret_cnt = RetCounter::new();
    let mut peers: PeerMap = PeerMap::new();
    let mut subject_var: String = var_name.to_string();
    let _spec = SpecActiveGuard::begin(format!("fuzz \"{}\"", fuzz.name), &entity.name, var_name, &fuzz.params, &fuzz.body);
    let _addresses = AddressChecksGuard::begin(&entity.name, factory_deploy);
    let _origin = TestOriginScope::begin();
    // A record parameter holding an enum is taken field by field: Forge
    // draws any byte for an enum, which the ABI decoder of the test function
    // rejects before the body runs. The record is rebuilt from its fields
    // with each enum bounded to its variants.
    let mut adapters: Vec<String> = Vec::new();
    let params: Vec<String> = fuzz
        .params
        .iter()
        .flat_map(|p| {
            let local = test_local(&p.name);
            if let Some((fields, build)) = record_enum_adapter(entity, program, &p.ty, &local, 0) {
                let rec = harness_sol_type(entity, &p.ty, true);
                adapters.push(format!("        {rec} {local} = {build};\n"));
                return fields.into_iter().map(|(n, t)| format!("{t} {n}")).collect::<Vec<_>>();
            }
            vec![format!(
                "{} {}",
                harness_sol_type(entity, &p.ty, true),
                local
            )]
        })
        .collect();
    let mut out = String::new();
    if let Some(tag) = &fuzz.tag {
        out.push_str(&format!("    /// @dev tag: {}\n", tag));
    }
    if let Some(n) = fuzz.runs {
        out.push_str(&format!(
            "    /// forge-config: default.fuzz.runs = {}\n",
            n
        ));
    }
    out.push_str(&format!(
        "    function testFuzz_{}({}) public {{\n",
        fn_name,
        params.join(", ")
    ));
    for a in &adapters {
        out.push_str(a);
    }

    // A pin that reads a fuzz parameter takes its bounded value: it is
    // seeded after the `bound` steps. The other pins are seeded before them,
    // since a bound may read the members they set; so is the deploy, unless
    // a parameter-reading pin supplies one of its arguments.
    let reads_params = |value: &Expr| {
        let mut refs = HashSet::new();
        expr_idents_for_assume_hoist(value, &mut refs);
        fuzz.params.iter().any(|p| refs.contains(&p.name))
    };
    let (dependent_pins, independent_pins): (Vec<(String, Expr)>, Vec<(String, Expr)>) =
        fuzz.init_state.iter().cloned().partition(|(_, v)| reads_params(v));
    let pins_read_params = !dependent_pins.is_empty();
    let split_pins = pins_read_params
        && (!default_deploy
            || factory_deploy_args_with_pins(entity, &independent_pins)
                == factory_deploy_args_with_pins(entity, &fuzz.init_state));
    // Otherwise pins that need statements are printed once, here, before the
    // call context predicts the subject's address from them.
    if !pins_read_params {
        for (_, v) in &fuzz.init_state {
            prehost(v, &mut out);
        }
    }
    let prologue_context = test_step_context(
        entity,
        var_name,
        setup_live || default_deploy,
        &fuzz.init_state,
        None,
        ctor_harness,
        None,
    );
    let deploy_and_seed = |out: &mut String| {
        for (_, v) in &fuzz.init_state {
            prehost(v, out);
        }
        if default_deploy {
            emit_factory_deploy_entity(&entity.name, var_name, &factory_deploy_args_with_pins(entity, &fuzz.init_state), out);
        }
        if !fuzz.init_state.is_empty() {
            gen_state_init(entity, &fuzz.init_state, var_name, program, out);
        }
    };
    if !pins_read_params {
        deploy_and_seed(&mut out);
    } else if split_pins {
        for (_, v) in &independent_pins {
            prehost(v, &mut out);
        }
        if default_deploy {
            emit_factory_deploy_entity(&entity.name, var_name, &factory_deploy_args_with_pins(entity, &fuzz.init_state), &mut out);
        }
        if !independent_pins.is_empty() {
            gen_state_init(entity, &independent_pins, var_name, program, &mut out);
        }
    }

    // Identity pins that read parameters may need locals printed later.
    if !pins_read_params
        && crate::analysis::scenario_addresses::subject_precedes_body(&entity.name, &fuzz.body)
    {
        emit_address_checks(&entity.name, &identity_ctor_args_sol(entity, &fuzz.init_state, &[], None), &mut out);
    }
    let mut pending_skip_from = fuzz.skip_from;

    let param_types: HashMap<String, String> = fuzz
        .params
        .iter()
        .map(|p| {
            (
                p.name.clone(),
                harness_sol_type(entity, &p.ty, true),
            )
        })
        .collect();
    let body = &fuzz.body;
    let hoisted_for_assumes = lets_to_hoist_before_assumes(body);
    let mut lets: std::collections::HashMap<String, String> = std::collections::HashMap::new();
    let mut let_exprs: std::collections::HashMap<String, Expr> = std::collections::HashMap::new();
    let mut let_types = param_types;
    // Forge `bound` must run before `assume` so cross-parameter preconditions
    // (e.g. `amount > 1000 - frz`) are checked on the narrowed values, not
    // the raw fuzz draw that `bound` would otherwise overwrite afterward.
    for step in body {
        if let TestStep::Bound {
            var,
            lo,
            hi,
            inclusive,
        } = step
        {
            let lo_s = gen_expr_test(lo, entity).unwrap_or_else(|| "0".to_string());
            let hi_s = gen_expr_test(hi, entity).unwrap_or_else(|| "0".to_string());
            let ty = bound_param_sol_ty(entity, &fuzz.params, var);
            out.push_str(&emit_bound_step(var, &ty, &lo_s, &hi_s, *inclusive));
        }
    }
    if split_pins {
        for (_, v) in &dependent_pins {
            prehost(v, &mut out);
        }
        gen_state_init(entity, &dependent_pins, var_name, program, &mut out);
    } else if pins_read_params {
        deploy_and_seed(&mut out);
    }
    // `let`s an `assume` reads take the bounded parameters.
    for (at, step) in body.iter().enumerate() {
        if let TestStep::Let { name, ty, value } = step {
            if !hoisted_for_assumes.contains(name) {
                continue;
            }
            let _value = pending_value_context(body, at, value, entity);
            let decl_ty = ty.clone();
                let sol_ty = gen_let_binding(entity, name, decl_ty.as_ref(), value, &mut out);
            let_types.insert(name.clone(), sol_ty);
            let_exprs.insert(name.clone(), value.clone());
            lets.insert(name.clone(), let_text(name, value));
        }
    }
    // Property `assume` steps may follow other `let` bindings; emit all
    // assumes before those later locals so underflowing preconditions
    // (e.g. `amount - 1`) are not evaluated on rejected fuzz inputs.
    for (at, step) in body.iter().enumerate() {
        if let TestStep::Assume { cond } = step {
            let _value = pending_value_context(body, at, cond, entity);
            prehost(cond, &mut out);
            let c = gen_assume_cond_for_vm_assume(cond, entity, Some(&let_types)).expect(T40_EXPECT);
            out.push_str(&format!("        vm.assume({});\n", c));
        }
    }

    drop(prologue_context);
    let mut pending_msg_value: Option<String> = None;
    let mut active_msg_prank: Option<String> = None;
    let mut subject_initialized = false;
    let mut mapping_pins_emitted = false;
    let mut subject_pins: Vec<(String, Expr)> = fuzz.init_state.clone();
    let mut i = 0;
    let mut call_scope: Option<usize> = None;
    while i < body.len() {
        close_step_scope(&mut out, &mut call_scope);
        if matches!(body[i], TestStep::Call { .. }) {
            call_scope = Some(out.len());
        }
        let _context = test_step_context(
            entity,
            &subject_var,
            setup_live || default_deploy || subject_initialized || subject_var != var_name,
            &fuzz.init_state,
            active_msg_prank.as_deref(),
            ctor_harness,
            pending_msg_value.as_deref(),
        );
        for e in step_pre_exprs(&body[i]) {
            prehost(e, &mut out);
        }
        match &body[i] {
            TestStep::Bound { .. } | TestStep::Assume { .. } => {
                i += 1;
            }
            TestStep::SetContext { namespace, fields } => {
                gen_context_block(
                    namespace,
                    fields,
                    entity,
                    var_name,
                    Some(&let_types),
                    value_local(body, i, &let_types),
                    &mut pending_msg_value,
                    &mut active_msg_prank,
                    &mut out,
                );
                i += 1;
            }
            TestStep::SetRegistry { entity_name, .. } => {
                out.push_str(&format!(
                    "        // registry {} -- skipped (TVM-specific)\n",
                    entity_name
                ));
                i += 1;
            }
            TestStep::Let { name, ty, value } => {
                if hoisted_for_assumes.contains(name) {
                    i += 1;
                    continue;
                }
                let decl_ty = ty.clone();
                let sol_ty = gen_let_binding(entity, name, decl_ty.as_ref(), value, &mut out);
                let_types.insert(name.clone(), sol_ty);
                let_exprs.insert(name.clone(), value.clone());
                lets.insert(name.clone(), let_text(name, value));
                i += 1;
            }
            TestStep::DeployPeer { binding, entity: peer_name, args, init_state } => {
                let assertions = collect_post_call_assertions(body, i + 1);
                match program.entities.iter().find(|e| &e.name == peer_name) {
                    Some(peer_entity) => {
                        gen_deploy_peer(
                            peer_entity,
                            binding,
                            args,
                            init_state,
                            program,
                            &mut peers,
                            active_msg_prank.as_deref(),
                            assertions.iter().find_map(|a| if let PostCallAssert::Throw(r) = a { Some(r) } else { None }),
                            i,
                            &let_types,
                            pending_msg_value.take().as_deref(),
                            &mut out,
                        );
                        // A deploy expected to fail creates no instance: the
                        // subject stays the one before it.
                        let failed = assertions.iter().any(|a| matches!(a, PostCallAssert::Throw(_)));
                        if peer_entity.name == entity.name && !failed {
                            subject_initialized = true;
                            // A later init call expecting `Create2Occupied`
                            // deploys at this instance's identity.
                            subject_pins = init_state.clone();
                            if let Some(p) = peers.get(binding) {
                                subject_var = p.var.clone();
                            }
                        }
                        if let Some(p) = peers.get(binding).filter(|_| !failed) {
                            let (var, is_subject) = (p.var.clone(), peer_entity.name == entity.name);
                            spec_frame_update(|a| {
                                a.names.insert(binding.clone(), vec![format!("address({var})")]);
                                a.instances.insert(binding.clone(), var.clone());
                                if is_subject {
                                    a.subject = var;
                                }
                            });
                        }
                    }
                    // Validator T24 rejects this; the comment keeps the
                    // generated file readable if it ever slips through.
                    None => out.push_str(&format!(
                        "        // deploy {} = {}(...): entity not found\n",
                        binding, peer_name
                    )),
                }
                gen_post_deploy_assertions(
                    &assertions,
                    program,
                    entity,
                    &subject_var,
                    &fuzz.name,
                    ret_cnt.current(),
                    &let_types,
                    &mut out,
                );
                i = i + 1 + assertions.len();
            }
            TestStep::Call { target, route, args } => {
                // Map pins, as in a `test`: written before the first call,
                // once the body's lets (and bounded parameters) exist.
                if !mapping_pins_emitted && !fuzz.init_state.is_empty() {
                    gen_mapping_pin_init(entity, &fuzz.init_state, var_name, program, &let_types, &mut out);
                    mapping_pins_emitted = true;
                }
                // A qualified call retargets the callee only: `expect state`
                // stays bound to the entity under test, which is what
                // `for <Entity>` in the header promises.
                let (call_entity, call_var) = match target {
                    Some(binding) => match peers.get(binding) {
                        Some(p) => (p.entity, p.var.clone()),
                        None => (entity, var_name.to_string()),
                    },
                    None => (entity, subject_var.clone()),
                };
                let assertions = collect_post_call_assertions(body, i + 1);
                if call_entity.name == entity.name
                    && is_init_route_call(call_entity, route)
                    && ctor_harness.is_some()
                {
                    let h = ctor_harness.unwrap();
                    if hoisted_subject_init_call_should_elide(
                        entity,
                        h,
                        call_var.as_str(),
                        var_name,
                        route,
                        args,
                        body,
                        i,
                        &lets,
                        &let_exprs,
                        active_msg_prank.as_deref(),
                    ) {
                        emit_init_state_assertions(
                            &assertions,
                            program,
                            entity,
                            route,
                            &subject_var,
                            &fuzz.name,
                            ret_cnt.current(),
                            &let_types,
                            &mut out,
                        );
                        subject_initialized = true;
                        i += 1 + assertions.len();
                        if let Some(TestStep::SetContext { namespace, fields }) = body.get(i) {
                            if should_skip_hoisted_msg(ctor_harness, namespace, fields, entity, &lets)
                            {
                                i += 1;
                            }
                        }
                        continue;
                    }
                }
                let call_var = call_var.as_str();
                let has_throw = assertions
                    .iter()
                    .any(|a| matches!(a, PostCallAssert::Throw(_)));
                let has_return = post_call_needs_return(&assertions);
                let has_effects = assertions
                    .iter()
                    .any(|a| matches!(a, PostCallAssert::Effects(_)));
                let subject_init =
                    call_entity.name == entity.name && is_init_route_call(call_entity, route);
                let init_override = if subject_init {
                    subject_init_call_lowering(
                        entity,
                        ctor_harness.is_some(),
                        subject_initialized,
                        &assertions,
                    )
                } else {
                    None
                };
                let prank_restore = active_msg_prank
                    .as_deref()
                    .or(ctor_harness.and_then(|h| h.prank_sender.as_deref()));
                let bound_args;
                let args: &[Expr] = if has_throw {
                    bound_args = bind_init_args_before_expect_revert(
                        call_entity, route, args, i, &let_types, &mut out,
                    );
                    &bound_args
                } else {
                    args
                };
                // An init call expecting `Create2Occupied` after a deploy of the subject
                // targets that instance's identity; any other deploys at the body's own.
                let occupied = assertions.iter().any(|a| {
                    matches!(a, PostCallAssert::Throw(r) if r.is_code(crate::platform_throw::CREATE2_OCCUPIED))
                });
                let pins: &[(String, Expr)] = match target {
                    None if occupied => &subject_pins,
                    None => &fuzz.init_state,
                    Some(_) => &[],
                };
                let bound_pins;
                let pins: &[(String, Expr)] = if has_throw && subject_init {
                    bound_pins = bind_identity_pins_before_expect_revert(
                        entity, pins, i, &let_types, &mut out,
                    );
                    &bound_pins
                } else {
                    pins
                };

                // Funding first: its condition may call (`predict*()`), and
                // `expectRevert` binds to the next call.
                if let Some(value) = pending_msg_value.as_deref() {
                    let payer = if subject_init {
                        active_msg_prank.as_deref().unwrap_or("address(this)")
                    } else if pending_skip_from && active_msg_prank.is_none() {
                        "address(1)"
                    } else {
                        prank_restore.unwrap_or("address(this)")
                    };
                    out.push_str(&format!(
                        "        if ({payer}.balance < {value}) vm.deal({payer}, {value});\n"
                    ));
                }
                if let Some(PostCallAssert::Throw(revert)) =
                    assertions.iter().find(|a| matches!(a, PostCallAssert::Throw(_)))
                {
                    gen_expect_revert(program, call_entity, revert, i, &let_types, &mut out);
                }
                if std::mem::take(&mut pending_skip_from) && active_msg_prank.is_none() {
                    out.push_str("        // skip from: prank as address(1) to pass from-check\n");
                    out.push_str("        vm.prank(address(1));\n");
                }
                if has_effects {
                    out.push_str("        vm.startStateDiffRecording();\n");
                }
                gen_call(
                    call_entity,
                    route,
                    args,
                    call_var,
                    has_return,
                    &fuzz.name,
                    deterministic,
                    factory_deploy,
                    ctor_harness.is_some(),
                    &mut ret_cnt,
                    Some(&let_types),
                    pending_msg_value.as_deref(),
                    init_override,
                    prank_restore,
                    pins,
                    has_throw,
                    &mut out,
                );
                pending_msg_value = None;
                if subject_init && !has_throw {
                    subject_initialized = true;
                }
                let effects = assertions.iter().filter_map(|a| match a {
                    PostCallAssert::Effects(elements) => Some(elements),
                    _ => None,
                });
                for (nth, elements) in effects.enumerate() {
                    gen_effect_observation(program, entity, elements, call_var, has_throw, i, nth, &let_types, &mut out);
                }

                for a in &assertions {
                    match a {
                        PostCallAssert::Return(value) => {
                            gen_expect_return(
                                call_entity,
                                &PendingReturn::Scalar(value.clone()),
                                route,
                                program,
                                &fuzz.name,
                                ret_cnt.current(),
                                Some(&let_types),
                                &mut out,
                            );
                        }
                        PostCallAssert::ReturnTuple(values) => {
                            gen_expect_return(
                                call_entity,
                                &PendingReturn::Tuple(values.clone()),
                                route,
                                program,
                                &fuzz.name,
                                ret_cnt.current(),
                                Some(&let_types),
                                &mut out,
                            );
                        }
                        PostCallAssert::ReturnLens(path, value) => {
                            gen_expect_return(
                                call_entity,
                                &PendingReturn::Lens(path.clone(), value.clone()),
                                route,
                                program,
                                &fuzz.name,
                                ret_cnt.current(),
                                Some(&let_types),
                                &mut out,
                            );
                        }
                        PostCallAssert::State(fields) => {
                            gen_expect_state(entity, fields, &subject_var, &fuzz.name, Some(&let_types), &mut out);
                        }
                        PostCallAssert::Effects(_) => {}
                        PostCallAssert::Pred(cond) => {
                            gen_expect_pred(cond, &fuzz.name, &mut out);
                        }
                        PostCallAssert::Throw(_) => {}
                    }
                }

                i = i + 1 + assertions.len();
            }
            TestStep::ExpectState { fields } => {
                gen_expect_state(entity, fields, &subject_var, &fuzz.name, Some(&let_types), &mut out);
                i += 1;
            }
            TestStep::ExpectEmit { .. } => {
                i += 1;
            }
            TestStep::ExpectThrow { .. }
            | TestStep::ExpectReturn { .. }
            | TestStep::ExpectReturnTuple { .. }
            | TestStep::ExpectReturnLens { .. }
            | TestStep::ExpectPred { .. }
            | TestStep::ExpectEffects { .. } => {
                emit_unbound_expect(&fuzz.name, &mut out);
                i += 1;
            }
            TestStep::SkipIf { .. } | TestStep::AdvanceTime { .. } => {
                // Invariant-action-only steps; ignored in `fuzz` bodies.
                i += 1;
            }
        }
    }
    close_step_scope(&mut out, &mut call_scope);

    if !peers.is_empty() {
        let bindings: Vec<String> = peers.keys().cloned().collect();
        out = drop_unused_peer_addresses(&out, &bindings);
    }
    out.push_str("    }\n");
    out
}

/// What an `expect throw` / `expect panic` asserts about the revert data.
enum Revert {
    Code(u32),
    Typed(ExpectThrowRef),
}

impl Revert {
    fn is_code(&self, code: u32) -> bool {
        matches!(self, Revert::Code(c) if *c == code)
    }
}

enum PostCallAssert {
    State(Vec<(FieldPath, Expr)>),
    Throw(Revert),
    Return(Expr),
    ReturnTuple(Vec<Expr>),
    ReturnLens(FieldPath, Expr),
    Effects(Vec<TestEffectElement>),
    Pred(Expr),
}

/// `vm.expectRevert` with the exact revert data. A typed revert's operands are
/// bound to locals of the declared parameter types first, so the expectation
/// binds to the call and solc renders the ABI from the types.
fn gen_expect_revert(
    program: &Program,
    callee: &Entity,
    revert: &Revert,
    step: usize,
    let_types: &HashMap<String, String>,
    out: &mut String,
) {
    let target = match revert {
        // Value sent to a non-payable entry point is rejected by Solidity's
        // own payable check, which reverts with no data (EVM_GAPS § 6, 90005).
        Revert::Code(code) if *code == crate::platform_throw::NON_PAYABLE_VALUE => {
            out.push_str("        vm.expectRevert(bytes(\"\"));\n");
            return;
        }
        Revert::Code(code) => {
            out.push_str(&format!(
                "        vm.expectRevert(bytes(\"{}\"));\n",
                crate::platform_throw::throw_revert_message(*code)
            ));
            return;
        }
        Revert::Typed(target) => target,
    };
    let (selector, args, types): (String, Vec<&Expr>, Vec<Type>) = match target {
        ExpectThrowRef::Custom { name, args } => {
            let (owner, decl) = match callee.errors.iter().find(|e| &e.name == name) {
                Some(decl) => (format!("{}.", callee.name), decl),
                None => (
                    String::new(),
                    program.errors.iter().find(|e| &e.name == name).expect("T41: asserted error is declared"),
                ),
            };
            (
                format!("{owner}{name}.selector"),
                args.iter().collect(),
                decl.params.iter().map(|p| p.ty.clone()).collect(),
            )
        }
        ExpectThrowRef::Panic(code) => {
            ("bytes4(keccak256(\"Panic(uint256)\"))".to_string(), vec![code], vec![Type::Simple("U256".into())])
        }
        _ => unreachable!("numeric reverts are `Revert::Code`"),
    };
    assert_eq!(args.len(), types.len(), "T41: asserted error arity");
    let mut operands = vec![selector];
    for (index, (expr, ty)) in args.iter().zip(&types).enumerate() {
        let local = format!("_cam_revert_{step}_arg_{index}");
        let mut value = gen_expr_test_typed(expr, callee, ty, Some(let_types));
        if matches!(ty, Type::Simple(t) if t == "bytes32") {
            value = coerce_to_bytes32(value);
        }
        out.push_str(&format!("        {} {local} = {value};\n", harness_sol_type(callee, ty, true)));
        operands.push(local);
    }
    out.push_str(&format!("        vm.expectRevert(abi.encodeWithSelector({}));\n", operands.join(", ")));
}

fn post_call_needs_return(assertions: &[PostCallAssert]) -> bool {
    assertions.iter().any(|a| match a {
        PostCallAssert::Return(_)
        | PostCallAssert::ReturnTuple(_)
        | PostCallAssert::ReturnLens(_, _) => true,
        PostCallAssert::Pred(cond) => expr_mentions_ident(cond, EXPECT_RESULT_NAME),
        _ => false,
    })
}

fn collect_post_call_assertions(body: &[TestStep], start: usize) -> Vec<PostCallAssert> {
    let mut result = Vec::new();
    let mut i = start;
    while i < body.len() {
        match &body[i] {
            TestStep::ExpectState { fields } => {
                result.push(PostCallAssert::State(fields.clone()));
            }
            TestStep::ExpectThrow { target } => {
                result.push(PostCallAssert::Throw(match target {
                    ExpectThrowRef::Custom { .. } | ExpectThrowRef::Panic(_) => Revert::Typed(target.clone()),
                    _ => Revert::Code(target.resolved_code()),
                }));
            }
            TestStep::ExpectReturn { value } => {
                result.push(PostCallAssert::Return(value.clone()));
            }
            TestStep::ExpectReturnTuple { values } => {
                result.push(PostCallAssert::ReturnTuple(values.clone()));
            }
            TestStep::ExpectReturnLens { path, value } => {
                result.push(PostCallAssert::ReturnLens(path.clone(), value.clone()));
            }
            TestStep::ExpectEffects { elements } => {
                result.push(PostCallAssert::Effects(elements.clone()));
            }
            TestStep::ExpectPred { cond } => {
                result.push(PostCallAssert::Pred(cond.clone()));
            }
            _ => break,
        }
        i += 1;
    }
    result
}

enum PendingReturn {
    Scalar(Expr),
    Tuple(Vec<Expr>),
    Lens(FieldPath, Expr),
}

/// Normalize a rendered Solidity expression for `bytes32(uint256(...))`
/// slot writes in Foundry `vm.store` seeding. `bool` literals must become
/// `0`/`1` (solc rejects `uint256(false)`), and `address` values route
/// through `uint160`.
fn vm_store_slot_value(entity: &Entity, rendered: &str, member: Option<&Member>) -> String {
    vm_store_word(entity, rendered, member.map(|m| &m.ty))
}

/// A value of type `ty` as the unsigned word `vm.store` writes: an address
/// through `uint160`, a `bool` as 0 / 1, a signed integer as its two's
/// complement at its own width, a `bytesN` through `uint(8N)`, a unit enum
/// through `uint8`.
fn vm_store_word(entity: &Entity, rendered: &str, ty: Option<&crate::ast::Type>) -> String {
    use crate::ast::Type;
    let sol = ty.map(|t| sol_type_entity(entity, t, false, &super::solidity::active_ctx()));
    let sol = sol.as_deref().unwrap_or("");
    if sol == "address" || matches!(ty, Some(Type::TypedAddress(_))) || rendered.starts_with("address(") {
        return format!("uint160({})", rendered);
    }
    match rendered {
        "true" => return "1".to_string(),
        "false" => return "0".to_string(),
        _ => {}
    }
    if sol == "bool" {
        return format!("({rendered} ? uint256(1) : uint256(0))");
    }
    if let Some(bits) = sol.strip_prefix("int").filter(|b| b.parse::<u32>().is_ok()) {
        return format!("uint{bits}({sol}({rendered}))");
    }
    if let Some(n) = sol.strip_prefix("bytes").and_then(|b| b.parse::<u32>().ok()) {
        return format!("uint{}({sol}({rendered}))", n * 8);
    }
    if is_unit_enum_type(entity, ty) {
        return format!("uint8({rendered})");
    }
    rendered.to_string()
}

/// A map literal `{ k => v, .. }`, or `{}` (an empty collection); callers
/// use it only where the member is a map.
fn is_hashmap_literal(expr: &Expr) -> bool {
    matches!(&expr.kind, ExprKind::RecordConstruct(name, _) if name == "__HashMap")
        || matches!(&expr.kind, ExprKind::EmptyCollection)
}

/// Seed `mapping(K => V)` slots via `vm.store` after test `let` bindings
/// that supply map keys are in scope (T-ARCH-014 / W2-BC-07b).
pub(crate) fn gen_mapping_pin_init(
    entity: &Entity,
    init_state: &[(String, Expr)],
    var_name: &str,
    program: &Program,
    let_types: &HashMap<String, String>,
    out: &mut String,
) {
    let layout = entity_storage_layout(entity, program);
    for (field_name, value) in init_state {
        if !is_hashmap_literal(value) {
            continue;
        }
        let member = entity.members.iter().find(|m| m.name == *field_name);
        let Some(info) = layout.lookup(field_name) else {
            continue;
        };
        if !matches!(info.kind, super::storage_layout::SlotKind::Mapping) {
            continue;
        }
        let entries: &[(String, Expr)] = match &value.kind {
            ExprKind::RecordConstruct(_, entries) => entries,
            ExprKind::EmptyCollection => &[],
            _ => continue,
        };
        // The member's sidecars, as the contract keeps them on an insert:
        // `_exists[k]`, and for an iterated map `_keys` / `_keys_index[k]`.
        let exists = layout.lookup(&format!("{field_name}_exists")).map(|i| i.slot);
        let keys = layout.lookup(&format!("{field_name}_keys")).map(|i| i.slot);
        let keys_index = layout.lookup(&format!("{field_name}_keys_index")).map(|i| i.slot);
        let key_bytes = member.and_then(|m| match &m.ty {
            crate::ast::Type::Generic(_, ps) => ps.first().map(|k| super::solidity::core::types::sol_type(k, false)),
            _ => None,
        });
        // A pin replaces the map (as on Lean): first remove what the
        // constructor wrote, found through the key list, with each entry's
        // `_exists` flag and `_keys_index`. Validation refuses (X01) a pin on
        // a map the constructor writes and that has no key list.
        if let (Some(ks), Some(ix), Some(ex)) = (keys, keys_index, exists) {
            let kt = key_bytes.as_deref().unwrap_or("uint256");
            let (bytes, _) = key_word(kt, "0");
            let per = 32 / bytes;
            let mask = if bytes == 32 { "type(uint256).max".to_string() } else { format!("((uint256(1) << {}) - 1)", bytes * 8) };
            // The key as `abi.encode` lays it out in the contract's own hashes.
            let key = if let Some(bits) = kt.strip_prefix("int").and_then(|b| b.parse::<u32>().ok()) {
                format!("int256(int{bits}(uint{bits}(__lane)))")
            } else if let Some(n) = kt.strip_prefix("bytes").and_then(|b| b.parse::<u32>().ok()).filter(|n| *n < 32) {
                format!("bytes32(__lane << {})", 256 - n * 8)
            } else {
                "__lane".to_string()
            };
            out.push_str(&format!(
                "        {{\n\
                 \x20           uint256 __n = uint256(vm.load(address({v}), bytes32(uint256({ks}))));\n\
                 \x20           for (uint256 __i = 0; __i < __n; ++__i) {{\n\
                 \x20               bytes32 __slot = bytes32(uint256(keccak256(abi.encode(uint256({ks})))) + __i / {per});\n\
                 \x20               uint256 __lane = (uint256(vm.load(address({v}), __slot)) >> ((__i % {per}) * {bits})) & {mask};\n\
                 \x20               vm.store(address({v}), bytes32(uint256(keccak256(abi.encode({key}, uint256({slot}))))), bytes32(0));\n\
                 \x20               vm.store(address({v}), bytes32(uint256(keccak256(abi.encode({key}, uint256({ex}))))), bytes32(0));\n\
                 \x20               vm.store(address({v}), bytes32(uint256(keccak256(abi.encode({key}, uint256({ix}))))), bytes32(0));\n\
                 \x20           }}\n\
                 \x20           vm.store(address({v}), bytes32(uint256({ks})), bytes32(0));\n\
                 \x20       }}\n",
                v = var_name,
                bits = bytes * 8,
                slot = info.slot,
            ));
        }
        for (key, val) in entries {
            let key_rendered = spec_frame_print_map_key(value, key).unwrap_or_else(|| {
                gen_expr_test_with_param_types(&crate::ast::decode_test_map_key(key), entity, let_types)
            });
            let val_ty = member.and_then(|m| match &m.ty {
                crate::ast::Type::Generic(_, ps) if ps.len() == 2 => Some(&ps[1]),
                _ => None,
            });
            let val_rendered = vm_store_word(entity, &gen_expr_test_with_param_types(val, entity, let_types), val_ty);
            // Solidity hashes a `string` / `bytes` key unpadded (packed)
            // ahead of the slot; every other key is one padded word.
            let packed_key = matches!(key_bytes.as_deref(), Some("string" | "bytes"));
            let entry_slot = |slot: u64| {
                if packed_key {
                    format!("bytes32(uint256(keccak256(abi.encodePacked(bytes({key_rendered}), uint256({slot})))))")
                } else {
                    format!("bytes32(uint256(keccak256(abi.encode({key_rendered}, uint256({slot})))))")
                }
            };
            if let Some(e) = exists {
                let flag = entry_slot(e);
                match (keys, keys_index) {
                    (Some(ks), Some(ix)) => {
                        let (bytes, word) = key_word(key_bytes.as_deref().unwrap_or("uint256"), &key_rendered);
                        let per = 32 / bytes;
                        let mask = if bytes == 32 { "type(uint256).max".to_string() } else { format!("((uint256(1) << {}) - 1)", bytes * 8) };
                        out.push_str(&format!(
                            "        if (vm.load(address({v}), {flag}) == bytes32(0)) {{\n\
                             \x20           uint256 __n = uint256(vm.load(address({v}), bytes32(uint256({ks}))));\n\
                             \x20           vm.store(address({v}), bytes32(uint256(keccak256(abi.encode({key_rendered}, uint256({ix}))))), bytes32(__n));\n\
                             \x20           bytes32 __slot = bytes32(uint256(keccak256(abi.encode(uint256({ks})))) + __n / {per});\n\
                             \x20           uint256 __shift = (__n % {per}) * {bits};\n\
                             \x20           uint256 __w = uint256(vm.load(address({v}), __slot));\n\
                             \x20           __w = (__w & ~({mask} << __shift)) | (({word} & {mask}) << __shift);\n\
                             \x20           vm.store(address({v}), __slot, bytes32(__w));\n\
                             \x20           vm.store(address({v}), bytes32(uint256({ks})), bytes32(__n + 1));\n\
                             \x20           vm.store(address({v}), {flag}, bytes32(uint256(1)));\n\
                             \x20       }}\n",
                            v = var_name,
                            bits = bytes * 8,
                        ));
                    }
                    _ => out.push_str(&format!("        vm.store(address({var_name}), {flag}, bytes32(uint256(1)));\n")),
                }
            }
            out.push_str(&format!(
                "        vm.store(address({}), {}, bytes32(uint256({})));\n",
                var_name,
                entry_slot(info.slot),
                val_rendered,
            ));
        }
    }
}

/// A map key's byte width in a packed `T[]` key array and its value as a
/// `uint256` word.
fn key_word(sol_ty: &str, key: &str) -> (u32, String) {
    match sol_ty {
        "address" => (20, format!("uint256(uint160({key}))")),
        "bool" => (1, format!("({key} ? uint256(1) : uint256(0))")),
        t if t.starts_with("uint") => (t[4..].parse::<u32>().map_or(32, |b| b / 8), format!("uint256({key})")),
        t if t.starts_with("int") => {
            let bytes = t[3..].parse::<u32>().map_or(32, |b| b / 8);
            (bytes, format!("uint256(int256({key}))"))
        }
        // `bytesN` converts only to the integer of its own width.
        t if t.starts_with("bytes") && t.len() > 5 => {
            let bytes = t[5..].parse::<u32>().unwrap_or(32);
            (bytes, format!("uint256(uint{}({t}({key})))", bytes * 8))
        }
        _ => (32, format!("uint256({key})")),
    }
}

/// The storage the test writes: proxy storage for an upgradeable entity.
fn entity_storage_layout(entity: &Entity, program: &Program) -> super::storage_layout::StorageLayout {
    match crate::codegen::solidity::core::ctx::active_upgrade_policy(&entity.name) {
        Some(_) => super::storage_layout::compute_layout_upgradeable(entity, program),
        None => super::storage_layout::compute_layout_with_program(entity, false, program),
    }
}

pub(crate) fn gen_state_init(
    entity: &Entity,
    init_state: &[(String, Expr)],
    var_name: &str,
    program: &Program,
    out: &mut String,
) {
    // Identity pins go to the deploy, which printed them already.
    for (name, v) in init_state {
        if entity.members.iter().any(|m| m.is_identity && &m.name == name) {
            continue;
        }
        prehost(v, out);
    }
    // Use the shared Solidity layout (including packing) so `vm.store`
    // writes land on the same slots the contract actually uses. A naive
    // "one member = one slot" counter under-counts when Solidity packs
    // e.g. `address` + `uint64` into a single word (T-G-001 / Governor
    // `m_quorum` lives at slot 3, not 4). Program-scope unit enums pack
    // as uint8 (PW3-O-003 / O-014).
    let layout = entity_storage_layout(entity, program);

    for (field_name, value) in init_state {
        let member = entity.members.iter().find(|m| m.name == *field_name);

        if let Some(m) = member {
            if m.is_identity {
                out.push_str(&format!(
                    "        // with {{ {}: ... }} -- identity member, set via constructor\n",
                    field_name
                ));
                continue;
            }
        }

        let Some(info) = layout.lookup(field_name) else {
            out.push_str(&format!(
                "        // with {{ {}: ... }} -- unknown member\n",
                field_name
            ));
            continue;
        };

        if matches!(info.kind, super::storage_layout::SlotKind::DynamicArray) {
            out.push_str(&format!(
                "        // with {{ {}: ... }} -- dynamic array init via vm.store not yet supported\n",
                field_name
            ));
            continue;
        }
        if matches!(info.kind, super::storage_layout::SlotKind::Mapping) {
            if is_hashmap_literal(value) {
                continue;
            }
            out.push_str(&format!(
                "        // with {{ {}: ... }} -- mapping init requires `{{ key => val }}` literal\n",
                field_name
            ));
            continue;
        }

        let val = vm_store_slot_value(
            entity,
            &gen_expr_test(value, entity).unwrap_or_else(|| "0".to_string()),
            member,
        );
        if layout.is_exclusive(info) {
            out.push_str(&format!(
                "        vm.store(address({}), bytes32(uint256({})), bytes32(uint256({})));\n",
                var_name, info.slot, val
            ));
            continue;
        }

        // Packed field: read-modify-write so we don't clobber neighbors
        // that share the slot. Solidity packs from the low-order bytes,
        // so the field occupies bits `[offset*8, offset*8 + size*8)`.
        let bit_offset = info.offset as u32 * 8;
        let bit_size = info.size as u32 * 8;
        // `bit_size` is in 1..=248 for packed values (full-slot values
        // take the branch above); an `address` is 160 bits, wider than a
        // `u128`, so the mask is computed in Solidity.
        let low_mask = format!("((uint256(1) << {bit_size}) - 1)");
        out.push_str("        {\n");
        out.push_str(&format!(
            "            bytes32 __cam_word = vm.load(address({}), bytes32(uint256({})));\n",
            var_name, info.slot
        ));
        out.push_str(&format!(
            "            uint256 __cam_mask = ~({} << {});\n",
            low_mask, bit_offset
        ));
        out.push_str("            uint256 __cam_cleared = uint256(__cam_word) & __cam_mask;\n");
        out.push_str(&format!(
            "            uint256 __cam_placed = (uint256({}) & {}) << {};\n",
            val, low_mask, bit_offset
        ));
        out.push_str(&format!(
            "            vm.store(address({}), bytes32(uint256({})), bytes32(__cam_cleared | __cam_placed));\n",
            var_name, info.slot
        ));
        out.push_str("        }\n");
    }
}

/// Non-identity, non-mapping state members forall-ized (`field: *` / bare
/// `*`) for an invariant instance, minus pinned and unsupported members.
/// These drive the randomized initial state on the dynamic (Foundry)
/// targets. Identity / mapping members and context (`msg::`/`sys::`) targets
/// are not seeded on the dynamic backends (Lean-only); they're filtered out.
pub(crate) fn forall_dynamic_fields<'a>(
    entity: &'a Entity,
    inst: &InvariantInstance,
) -> Vec<&'a Member> {
    use std::collections::HashSet;
    let spec = &inst.forall_state;
    let pinned: HashSet<&str> = inst.init.iter().map(|(n, _)| n.as_str()).collect();

    // Candidate field names, in declaration order for `*`, then explicit
    // `field: *` targets.
    let mut candidates: Vec<&str> = Vec::new();
    if spec.all_state {
        for m in &entity.members {
            candidates.push(m.name.as_str());
        }
    }
    for t in &spec.targets {
        if let ForallTarget::StateField(f) = t {
            candidates.push(f.as_str());
        }
    }

    let mut out: Vec<&Member> = Vec::new();
    for name in candidates {
        if let Some(m) = entity.members.iter().find(|m| m.name == name) {
            if m.is_identity || is_mapping_type(&m.ty) {
                continue;
            }
            if pinned.contains(name) || out.iter().any(|x: &&Member| x.name == name) {
                continue;
            }
            out.push(m);
        }
    }
    out
}

/// Solidity expression producing a fuzzer-seeded random initial value for a
/// forall-ized member on the Foundry target (`vm.random*` cheatcodes). The
/// result is always a `uint256` so it can flow through `gen_state_init`'s
/// `vm.store(..., bytes32(uint256(<value>)))` write. The sample is shaped to
/// the member's type so the seeded slot is canonical: `bool` collapses to
/// `0/1` and `address` masks to 160 bits (a raw 32-byte word would leave the
/// slot "dirty", which Solidity bool reads in particular mishandle).
fn foundry_random_init_value(ty: &Type) -> String {
    match ty {
        Type::Simple(n) if n == "bool" => "vm.randomUint() % 2".to_string(),
        Type::Simple(n) if n == "address" => "uint256(uint160(vm.randomUint()))".to_string(),
        _ => "vm.randomUint()".to_string(),
    }
}

/// Emit the `uint256 __fa_<prefix><field> = vm.random*();` locals and the
/// `vm.store` writes that seed an invariant's forall-ized initial state on
/// the Foundry target. `prefix` disambiguates per-instance locals in the
/// multi-entity form (empty for single-entity).
fn gen_forall_state_init(
    entity: &Entity,
    fields: &[&Member],
    var_name: &str,
    prefix: &str,
    program: &Program,
    out: &mut String,
) {
    if fields.is_empty() {
        return;
    }
    out.push_str("        // forall init: randomized starting state (vm.random* cheatcodes)\n");
    let mut pins: Vec<(String, Expr)> = Vec::new();
    for m in fields {
        let local = format!("__fa_{}{}", prefix, m.name);
        // A `bool` sample is declared `bool` so the storage writer, which
        // turns a `bool` into 0 / 1, reads it as one.
        let is_bool = sol_type_entity(entity, &m.ty, false, &super::solidity::active_ctx()) == "bool";
        // A unit enum is sampled among its variants: any other byte is not a
        // value of the type, and reading it panics (0x21).
        let enum_variants = match &m.ty {
            Type::Simple(n) => entity
                .enums
                .iter()
                .find(|e| &e.name == n)
                .cloned()
                .or_else(|| super::solidity::active_ctx().lookup_enum(n))
                .filter(|e| e.variants.iter().all(|v| v.fields.is_empty()))
                .map(|e| e.variants.len()),
            _ => None,
        };
        if is_bool {
            out.push_str(&format!("        bool {} = vm.randomUint() % 2 == 1;\n", local));
        } else if let Some(n) = enum_variants.filter(|n| *n > 0) {
            out.push_str(&format!("        uint256 {} = vm.randomUint() % {};\n", local, n));
        } else {
            out.push_str(&format!(
                "        uint256 {} = {};\n",
                local,
                foundry_random_init_value(&m.ty),
            ));
        }
        pins.push((m.name.clone(), harness_local(local)));
    }
    gen_state_init(entity, &pins, var_name, program, out);
}

/// The address an invariant's actions are sent from, when the invariant says:
/// the caller Foundry drew from `senders { … }` or from the one-address pool of
/// a `ctx { msg::sender: X }` pin. Beside a `deploy { … }` the pin is not in the
/// pool ([`gen_invariant_foundry_ctx`]), so it is named directly.
fn action_sender(inv: &InvariantDecl, entity: &Entity) -> Option<String> {
    if !inv.senders.is_empty() {
        return Some("msg.sender".to_owned());
    }
    let pin = inv
        .context
        .entries
        .iter()
        .find(|e| e.namespace == "msg" && e.field == "sender")?
        .value
        .as_ref()?;
    Some(if super::invariant_harness::has_explicit_deploy(inv) {
        gen_address_expr_test(pin, entity)
    } else {
        "msg.sender".to_owned()
    })
}

/// Emit the `ctx { ... }` setup for a Foundry invariant `setUp`. Concrete pins
/// map to `vm.warp` / `targetSender`; a forall (`*`) on `sys::now` randomizes
/// the initial timestamp, while a forall on `msg::sender` simply leaves the
/// sender pool unrestricted so Foundry fuzzes `msg.sender` per call.
fn gen_invariant_foundry_ctx(
    ctx: &ContextSpec,
    entity: &Entity,
    skip_ctx_sender_target_pool: bool,
    out: &mut String,
) {
    for e in &ctx.entries {
        match (e.namespace.as_str(), e.field.as_str()) {
            ("sys", "now") | ("sys", "timestamp") => match &e.value {
                Some(v) => {
                    let s = gen_expr_test(v, entity).unwrap_or_else(|| "0".to_string());
                    out.push_str(&format!("        vm.warp({});\n", s));
                }
                None => out
                    .push_str("        vm.warp(vm.randomUint()); // ctx { sys::now: * }\n"),
            },
            ("msg", "sender") => match &e.value {
                Some(_) if skip_ctx_sender_target_pool => {
                    out.push_str(
                        "        // ctx { msg::sender }: deploy { } present — not added to targetSender pool (PL-F-INV-04-CTX)\n",
                    );
                }
                Some(v) => {
                    let s = gen_address_expr_test(v, entity);
                    out.push_str(&format!("        targetSender({});\n", s));
                }
                None => out.push_str(
                    "        // ctx { msg::sender: * }: senders left unrestricted (Foundry fuzzes msg.sender per call)\n",
                ),
            },
            // Wired into the handler, which sends it (`trace_value_arg`).
            ("msg", "value") => {}
            (ns, f) => out.push_str(&format!(
                "        // ctx {{ {}::{} }}: not lowered on the Foundry invariant target\n",
                ns, f,
            )),
        }
    }
}

fn gen_context_block(
    namespace: &str,
    fields: &[(String, Expr)],
    entity: &Entity,
    var_name: &str,
    let_types: Option<&HashMap<String, String>>,
    value_local: Option<String>,
    pending_msg_value: &mut Option<String>,
    active_msg_prank: &mut Option<String>,
    out: &mut String,
) {
    match namespace {
        "msg" => {
            for (field, value) in fields {
                match field.as_str() {
                    "sender" => {
                        let val = gen_expr_test_typed(
                            value,
                            entity,
                            &Type::Simple("address".to_string()),
                            let_types,
                        );
                        gen_msg_sender_start_prank(&val, out);
                        *active_msg_prank = Some(val);
                    }
                    "value" => {
                        let val = gen_expr_test(value, entity).unwrap_or_else(|| "0".to_string());
                        *pending_msg_value = Some(match &value_local {
                            Some(local) => {
                                out.push_str(&format!("        uint256 {local} = {val};\n"));
                                local.clone()
                            }
                            None => val,
                        });
                    }
                    "timestamp" => {
                        let val = gen_expr_test(value, entity).unwrap_or_else(|| "0".to_string());
                        out.push_str(&format!("        vm.warp({});\n", val));
                    }
                    _ => {
                        out.push_str(&format!(
                            "        // msg.{} -- not directly supported on EVM\n",
                            field
                        ));
                    }
                }
            }
        }
        "sys" => {
            for (field, value) in fields {
                // A pin the checker does not type (an alias it does not know)
                // has no lowering: it stays a comment below.
                let known = matches!(
                    field.as_str(),
                    "now" | "timestamp" | "balance" | "blockNumber" | "block_number" | "number" | "logicaltime"
                        | "chainid" | "chainId" | "chain_id"
                );
                let val = if known { spec_frame_print(value) } else { None };
                let Some(val) = val.or_else(|| (field == "origin").then(String::new)) else {
                    out.push_str(&format!("        // sys.{} -- not directly supported on EVM\n", field));
                    continue;
                };
                match field.as_str() {
                    "origin" => {
                        // Foundry sets `tx.origin` only together with a prank;
                        // with no `msg { sender }` the sender stays the test.
                        let origin = gen_expr_test_typed(value, entity, &Type::Simple("address".to_string()), let_types);
                        TEST_ORIGIN.with(|o| *o.borrow_mut() = Some(origin));
                        let sender = active_msg_prank.get_or_insert_with(|| "address(this)".to_string()).clone();
                        gen_msg_sender_start_prank(&sender, out);
                    }
                    "now" | "timestamp" => {
                        out.push_str(&format!("        vm.warp({});\n", val));
                    }
                    "balance" => {
                        out.push_str(&format!(
                            "        vm.deal(address({}), {});\n",
                            var_name, val
                        ));
                    }
                    "blockNumber" | "block_number" | "number" | "logicaltime" => {
                        out.push_str(&format!("        vm.roll({});\n", val));
                    }
                    "chainid" | "chainId" | "chain_id" => {
                        out.push_str(&format!("        vm.chainId({});\n", val));
                    }
                    _ => {
                        out.push_str(&format!(
                            "        // sys.{} -- not directly supported on EVM\n",
                            field
                        ));
                    }
                }
            }
        }
        _ => {
            out.push_str(&format!(
                "        // {} context -- not supported on EVM\n",
                namespace
            ));
        }
    }
}

fn spec_let_sol_type(entity: &Entity, decl_ty: Option<&Type>, value: &Expr) -> String {
    if let Some(t) = decl_ty {
        return harness_sol_type(entity, t, true);
    }
    let rendered = spec_frame_print_lines(value).map(|(_, v)| v).unwrap_or_else(|| spec_print(value));
    if rendered.starts_with("address(") {
        return "address".to_string();
    }
    // The checked type of the value (a literal's settles at its first typed
    // use), as the checked printer declares a local of that type (P11b-6f).
    let owner = SPEC_FRAME.with(|f| f.borrow().active.as_ref().map(|a| a.owner.clone()));
    let (_, checked) = owner.and_then(|o| spec_lookup(&o, value)).unwrap_or_else(|| panic!("test `let` value is not checked: {:?}", value.kind));
    let ctx = super::solidity::active_ctx();
    super::solidity::core::scratch::with_active_scratch(|scratch| {
        super::solidity::core::checked::sol_decl_type(&checked.ty, &ctx, scratch)
    })
}

fn gen_let_binding(
    entity: &Entity,
    name: &str,
    decl_ty: Option<&Type>,
    value: &Expr,
    out: &mut String,
) -> String {
    let ty = spec_let_sol_type(entity, decl_ty, value);
    let _ = entity;
    let val = spec_print_hosted(value, out);
    out.push_str(&format!("        {} {} = {};\n", ty, test_local(name), val));
    ty
}

pub(crate) fn is_address_type(ty: &Type) -> bool {
    matches!(ty, Type::Simple(s) if s == "address") || matches!(ty, Type::TypedAddress(_))
}

fn gen_address_expr_test(expr: &Expr, entity: &Entity) -> String {
    if let ExprKind::IntLiteral(v) = &expr.kind {
        // The slot is an address, so any literal that fits 160 bits is one
        // (a full 40-digit address is not "address-shaped" by the 64-bit rule).
        let digits = crate::ast::u256_hex_digits(v);
        if crate::ast::u256_is_address_shaped(v) || digits.as_bytes()[..24].iter().all(|c| *c == b'0') {
            return format!("address(uint160(uint256(0x{digits})))");
        }
    }
    gen_expr_test(expr, entity).unwrap_or_else(|| "address(0)".to_string())
}

const T40_EXPECT: &str = "unlowerable `assume` must be rejected by validator rule T40";

/// Lower an `assume` precondition for `vm.assume`; `None` when the
/// expression has no Solidity lowering (rejected up front by T40).
fn gen_assume_cond_for_vm_assume(
    cond: &Expr,
    entity: &Entity,
    param_types: Option<&HashMap<String, String>>,
) -> Option<String> {
    match param_types {
        Some(types) => super::solidity::core::scratch::with_active_scratch(|scratch| {
            for (name, ty) in types {
                scratch.borrow_mut().push_let_binding(name, ty);
            }
            let out = gen_expr_test(cond, entity);
            for name in types.keys() {
                scratch.borrow_mut().pop_let_binding(name);
            }
            out
        }),
        None => gen_expr_test(cond, entity),
    }
}

/// Lower a test/fuzz expression with fuzz/property parameter types registered
/// on the emit scratch so `actual_sol_type` sees `address` params during
/// `assume holder != 0x00…00` lowering.
fn gen_expr_test_with_param_types(
    expr: &Expr,
    entity: &Entity,
    param_types: &HashMap<String, String>,
) -> String {
    super::solidity::core::scratch::with_active_scratch(|scratch| {
        for (name, ty) in param_types {
            scratch.borrow_mut().push_let_binding(name, ty);
        }
        let out = gen_expr_test(expr, entity).unwrap_or_else(|| "true".to_string());
        for name in param_types.keys() {
            scratch.borrow_mut().pop_let_binding(name);
        }
        out
    })
}

/// [`gen_expr_test`] at a declared type: the checked IR already carries it.
#[track_caller]
pub(crate) fn gen_expr_test_typed(
    expr: &Expr,
    _entity: &Entity,
    _ty: &Type,
    _let_types: Option<&HashMap<String, String>>,
) -> String {
    spec_print(expr)
}

/// Wrap a word-sized Solidity expression so it lands in a `bytes32` position.
///
/// Both conversions are explicit and lossless, so this is correct whatever the
/// expression already is — including a `bytes32`, where `uint256(...)` is the
/// identity. An address-typed expression is left alone: `uint256(address)` is
/// not a legal conversion, and an address in a `bytes32` slot is a source
/// error worth surfacing as one rather than papering over.
fn coerce_to_bytes32(sol: String) -> String {
    // Only a bare integer literal: any other value already has its type.
    let t = sol.trim();
    let literal = t.chars().all(|c| c.is_ascii_digit())
        || t.strip_prefix("0x").is_some_and(|h| !h.is_empty() && h.chars().all(|c| c.is_ascii_hexdigit()));
    if !literal {
        return sol;
    }
    format!("bytes32(uint256({}))", sol)
}

fn solidity_call_modifier(msg_value: Option<&str>) -> String {
    msg_value
        .map(|v| format!("{{value: {}}}", v))
        .unwrap_or_default()
}

fn deployment_argument_types(entity: &Entity) -> Vec<Type> {
    entity.members.iter().filter(|m| m.is_identity).map(|m| m.ty.clone())
        .chain(find_init_route(entity).into_iter().flat_map(|r| r.params.iter().map(|p| p.ty.clone())))
        .collect()
}

/// Foundry's next-call expectation must not intercept external calls made while
/// evaluating arguments (notably factory.predict*). Freeze typed operands first.
#[allow(clippy::too_many_arguments)]
fn prepare_expected_revert(
    program: &Program, entity: &Entity, types: &[Type], args: &[String],
    expected_throw: Option<&Revert>, step_index: usize,
    let_types: &HashMap<String, String>, out: &mut String,
) -> Vec<String> {
    let Some(revert) = expected_throw else {
        return args.to_vec();
    };
    assert_eq!(types.len(), args.len(), "validated expected-revert argument arity");
    let prepared = types.iter().zip(args).enumerate().map(|(index, (ty, expr))| {
        let name = format!("_cam_expect_{step_index}_arg_{index}");
        let ty = harness_sol_type(entity, ty, true);
        out.push_str(&format!("        {ty} {name} = {expr};\n"));
        name
    }).collect();
    gen_expect_revert(program, entity, revert, step_index, let_types, out);
    prepared
}

fn format_solidity_route_call(
    var_name: &str,
    route: &str,
    value_modifier: &str,
    args_joined: &str,
) -> String {
    let route = sol_sanitize_ident(route);
    if args_joined.is_empty() {
        format!("{}.{}{}()", var_name, route, value_modifier)
    } else {
        format!("{}.{}{}({})", var_name, route, value_modifier, args_joined)
    }
}

/// A unit enum (a Solidity `enum`): forge-std's `assertEq` has no overload
/// for it, so both sides compare as `uint256`.
fn is_unit_enum_type(entity: &Entity, ty: Option<&Type>) -> bool {
    ty.is_some_and(|t| state_is_plain_enum(entity, &super::solidity::active_ctx(), t))
}

/// Whether `value` compares with a `ty` as `uint256`: `Enum::Variant` of a
/// unit enum does, a variant without a payload of a payload enum (a struct)
/// does not.
fn compares_as_uint(entity: &Entity, ty: Option<&Type>, value: &Expr) -> bool {
    is_unit_enum_type(entity, ty)
        || matches!(&value.kind, ExprKind::EnumVariant(_, _))
            && !ty.is_some_and(|t| state_payload_enum(entity, &super::solidity::active_ctx(), t).is_some())
}

/// How a test contract names the types `scope` declares: `Entity.`, or nothing
/// for the program's (whose scope has no name).
fn harness_qualifier(scope: &Entity) -> String {
    if scope.name.is_empty() {
        String::new()
    } else {
        format!("{}.", scope.name)
    }
}

/// `ty`'s Solidity type as a test contract names it: what `entity` declares
/// (a record, an enum, an array or `Option` carrier of one) is `Entity.Name`.
fn harness_sol_type(entity: &Entity, ty: &Type, in_param: bool) -> String {
    let sol = sol_type_entity(entity, ty, in_param, &super::solidity::active_ctx());
    super::solidity::core::types::qualify_own(entity, &harness_qualifier(entity), sol)
}

/// The zero value of `ty` as a test contract spells it.
fn harness_zero_value(entity: &Entity, ty: &Type) -> String {
    let ctx = super::solidity::active_ctx();
    super::solidity::core::types::zero_value(entity, ty, &ctx, Naming { own: &harness_qualifier(entity), inside: None })
}

fn gen_call(
    entity: &Entity,
    route: &str,
    args: &[Expr],
    var_name: &str,
    needs_return: bool,
    _test_name: &str,
    _deterministic: bool,
    _factory_deploy: bool,
    ctor_hoisted: bool,
    ret_cnt: &mut RetCounter,
    let_types: Option<&HashMap<String, String>>,
    msg_value: Option<&str>,
    init_override: Option<InitCallLowering>,
    prank_restore_after_init: Option<&str>,
    identity_pins: &[(String, Expr)],
    expects_throw: bool,
    out: &mut String,
) {
    // G-U7: `gen_expr` already lowers address-shaped hex literals as
    // `address(uint160(0x...))`, so a bare `call setFeeTo(0x000…d03)`
    // lowers to a valid Solidity call without an extra wrapper here.
    //
    // A `bytes32` parameter is the exception. Solidity refuses an integer
    // literal there, and a test that writes `call permit(..., 1, 2)` for two
    // signature halves is writing the ordinary thing — the halves are opaque
    // words and a test rarely cares which. Coerce by the declared parameter
    // type so the source stays readable.
    let declared = entity
        .routes
        .iter()
        .find(|r| r.name == route)
        .map(|r| r.params.iter().map(|p| p.ty.clone()).collect::<Vec<_>>())
        .unwrap_or_default();
    let arg_strs: Vec<String> = match entity.routes.iter().find(|r| r.name == route) {
        Some(r) => r
            .params
            .iter()
            .zip(args.iter())
            .map(|(p, a)| gen_expr_test_typed(a, entity, &p.ty, let_types))
            .collect(),
        None => args
            .iter()
            .map(|a| gen_expr_test(a, entity).unwrap_or_else(|| "0".to_string()))
            .collect(),
    };
    let arg_strs: Vec<String> = arg_strs
        .into_iter()
        .enumerate()
        .map(|(idx, sol)| {
            match declared.get(idx) {
                Some(Type::Simple(t)) if t == "bytes32" => coerce_to_bytes32(sol),
                _ => sol,
            }
        })
        .collect();

    // `call constructor(args)` redeploys via CambrianFactory (BUG-U4 U4-4).
    let effective_route: &str = if is_init_route_call(entity, route) {
        let mode = init_override.unwrap_or_else(|| {
            if ctor_hoisted && has_non_identity_init_params(entity) {
                InitCallLowering::Elide
            } else {
                InitCallLowering::FactoryDeploy
            }
        });
        match mode {
            InitCallLowering::Elide => return,
            InitCallLowering::FactoryDeploy => {
                let mut deploy_args = identity_ctor_args_sol(entity, identity_pins, &[], None);
                if has_non_identity_init_params(entity) {
                    deploy_args.extend(arg_strs.clone());
                }
                // A deploy expected to revert returns no instance: the
                // subject keeps the one it had.
                let (decl, target) = if expects_throw {
                    (Some(entity.name.as_str()), format!("_cam_discarded_{}", ret_cnt.bump()))
                } else {
                    (None, var_name.to_string())
                };
                super::evm_harness_factory::emit_factory_deploy_valued(
                    &entity.name,
                    decl,
                    &target,
                    &deploy_args,
                    msg_value,
                    super::solidity::active_ctx().allow_constructor_payable,
                    out,
                );
                return;
            }
            InitCallLowering::InitializeOnInstance => {
                out.push_str("        vm.stopPrank();\n");
                out.push_str("        vm.startPrank(address(_cambrianFactory));\n");
                let bootstrap = crate::codegen::solidity::core::ctx::active_upgrade_policy(&entity.name)
                    .map_or("initialize", |p| p.bootstrap_name());
                out.push_str(&format!(
                    "        {}.{}({});\n",
                    var_name,
                    bootstrap,
                    arg_strs.join(", ")
                ));
                match prank_restore_after_init {
                    Some(sender) => gen_msg_sender_start_prank(sender, out),
                    None => out.push_str("        vm.stopPrank();\n"),
                }
                return;
            }
        }
    } else {
        route
    };

    let args_joined = arg_strs.join(", ");
    let route_obj = entity.routes.iter().find(|r| r.name == route);
    // A route without `payable` takes no `{value: ..}`: a zero value is
    // dropped, any other goes through a low-level call that reverts as the
    // EVM does.
    let payable = route_obj.is_none_or(|r| crate::analysis::route_facts::route_accepts_native_value(r, entity));
    let msg_value = match msg_value {
        Some(v) if !payable && super::evm_harness_factory::is_zero_value(v) => None,
        other => other,
    };
    let rejected_value = msg_value.filter(|_| !payable && special_entry_calldata(effective_route).is_none());
    let value_modifier = solidity_call_modifier(msg_value);

    let ret_type = route_obj.and_then(|r| r.return_type.as_ref());
    let has_return = ret_type
        .map(|t| !matches!(t, Type::Simple(ref s) if s == "()"))
        .unwrap_or(false);

    if needs_return && has_return {
        let ret_type = ret_type.unwrap();
        // Use a fresh `_ret_<n>` so consecutive calls in the same test
        // body don't redeclare the same Solidity local. The caller
        // (`gen_expect_return`) reads back via the same counter.
        let n = ret_cnt.bump();
        let result_names = match ret_type {
            Type::Tuple(items) => (0..items.len()).map(|i| format!("_ret_{n}_{i}")).collect(),
            _ => vec![format!("_ret_{n}")],
        };
        spec_frame_update(|a| {
            a.names.insert(crate::ast::EXPECT_RESULT_NAME.to_string(), result_names);
        });
        // `in_param: true` is what appends the data location. A Solidity
        // local holding a reference type needs one exactly as a parameter
        // does — `string _ret_1 = t.name();` does not compile — and the flag
        // is the only thing that distinguishes `string` from
        // `string memory`. Passing `false` here produced a test file that
        // failed to compile for every entity carrying a `String` view, which
        // is why `ERC20.test.cam` never asserts on `name()`.
        let local = |ty: &Type| {
            harness_sol_type(entity, ty, true)
        };
        let locals: Vec<(String, String)> = match ret_type {
            Type::Tuple(items) => {
                items.iter().enumerate().map(|(i, t)| (local(t), format!("_ret_{n}_{i}"))).collect()
            }
            _ => vec![(local(ret_type), format!("_ret_{n}"))],
        };
        if let Some(v) = rejected_value {
            // The low-level call sits in its own scope; its results do not.
            for (ty, name) in &locals {
                out.push_str(&format!("        {ty} {name};\n"));
            }
            let names: Vec<&str> = locals.iter().map(|(_, name)| name.as_str()).collect();
            let types: Vec<&str> = locals
                .iter()
                .map(|(ty, _)| ty.split_whitespace().next().unwrap_or(ty))
                .collect();
            let decode = format!("({}) = abi.decode(__cbr_data, ({}));", names.join(", "), types.join(", "));
            push_valued_low_level_call(var_name, effective_route, v, &args_joined, Some(&decode), out);
            return;
        }
        let call = format_solidity_route_call(var_name, effective_route, &value_modifier, &args_joined);
        let decls: Vec<String> = locals.iter().map(|(ty, name)| format!("{ty} {name}")).collect();
        if matches!(ret_type, Type::Tuple(_)) {
            out.push_str(&format!("        ({}) = {};\n", decls.join(", "), call));
        } else {
            out.push_str(&format!("        {} = {};\n", decls[0], call));
        }
    } else if let Some(v) = rejected_value {
        push_valued_low_level_call(var_name, effective_route, v, &args_joined, None, out);
    } else {
        out.push_str(&route_call_stmt(var_name, effective_route, &value_modifier, &args_joined, OnRevert::Bubble));
    }
}

/// A call carrying `value` to a route that is not `payable`, which solc refuses
/// as `{value: ..}`: a low-level call that reverts as the EVM does. `decode`
/// is a statement over the returned `__cbr_data` when the value was zero.
fn push_valued_low_level_call(var: &str, route: &str, value: &str, args: &str, decode: Option<&str>, out: &mut String) {
    let sep = if args.is_empty() { "" } else { ", " };
    let decode = decode.map(|d| format!("            {d}\n")).unwrap_or_default();
    out.push_str(&format!(
        "        {{\n            (bool __cbr_ok, bytes memory __cbr_data) = address({var}).call{{value: {value}}}(abi.encodeWithSelector({var}.{}.selector{sep}{args}));\n            if (!__cbr_ok) {{ assembly (\"memory-safe\") {{ revert(add(__cbr_data, 32), mload(__cbr_data)) }} }}\n{decode}        }}\n",
        sol_sanitize_ident(route)
    ));
}

fn gen_expect_pred(cond: &Expr, test_name: &str, out: &mut String) {
    // `result` (and `result.i` of a tuple) is the call's `_ret_N` in the frame.
    let sol = spec_print_hosted(cond, out);
    out.push_str(&format!(
        "        assertTrue({sol}, \"test '{test_name}': expect predicate failed\");\n"
    ));
}

/// `assertEq` where forge-std has an overload; a record, array, `Option` or
/// payload enum compares through its structural-equality helper instead
/// (forge-std has no `assertEq` for those).
fn assert_eq_line(entity: &Entity, ty: Option<&Type>, lhs: &str, rhs: &str, msg: &str) -> String {
    if let Some(ty) = ty {
        let ctx = super::solidity::active_ctx();
        let sol = harness_sol_type(entity, ty, false);
        let root = sol.trim_end_matches("[]");
        // forge-std's array overloads.
        let forge_array = sol.strip_suffix("[]").is_some_and(|e| {
            matches!(e, "uint256" | "int256" | "address" | "bool" | "bytes32" | "string" | "bytes")
        });
        // An entity's own record compares by its ABI encoding.
        if root.strip_prefix(&format!("{}.", entity.name)).is_some_and(|n| entity.records.iter().any(|r| r.name == n)) {
            return format!("        assertEq(keccak256(abi.encode({lhs})), keccak256(abi.encode({rhs})), \"{msg}\");\n");
        }
        if !forge_array && !matches!(sol.as_str(), "string" | "bytes") && super::solidity::core::equality::is_structural(&sol, None, &ctx) {
            let eq = super::solidity::core::scratch::with_active_scratch(|scratch| {
                super::solidity::core::equality::gen_eq(&sol, lhs, rhs, None, &ctx, scratch)
            });
            return format!("        assertTrue({eq}, \"{msg}\");\n");
        }
    }
    format!("        assertEq({lhs}, {rhs}, \"{msg}\");\n")
}

fn gen_expect_return(
    entity: &Entity,
    pending: &PendingReturn,
    route_name: &str,
    _program: &Program,
    test_name: &str,
    ret_n: u32,
    let_types: Option<&HashMap<String, String>>,
    out: &mut String,
) {
    let route = entity.routes.iter().find(|route| route.name == route_name);
    let ret_ty = route.and_then(|r| r.return_type.as_ref());
    match pending {
        PendingReturn::Scalar(v) => prehost(v, out),
        PendingReturn::Tuple(vs) => vs.iter().for_each(|v| prehost(v, out)),
        PendingReturn::Lens(_, v) => prehost(v, out),
    }

    let n = ret_n;
    match pending {
        PendingReturn::Scalar(value) => {
            // Bare lets / literals: coerce to the route return type (TYPED-LIT).
            // Complex oracles still use the route IR path.
            let expected = if ret_ty.is_some()
                && matches!(&value.kind, ExprKind::Ident(_) | ExprKind::IntLiteral(_))
            {
                gen_expr_test_typed(value, entity, ret_ty.unwrap(), let_types)
            } else {
                spec_print(value)
            };
            // forge-std `assertEq` has no enum overload, so when the
            // expected value is `EnumName.Variant` we cast both sides
            // to uint256 to land on the integer overload.
            let (lhs, rhs) = if compares_as_uint(entity, ret_ty, value) {
                (
                    format!("uint256(_ret_{})", n),
                    format!("uint256({})", expected),
                )
            } else {
                (format!("_ret_{}", n), expected)
            };
            out.push_str(&assert_eq_line(entity, ret_ty, &lhs, &rhs, &format!("test '{test_name}': return value mismatch")));
        }
        PendingReturn::Tuple(values) => {
            let elem_tys: Vec<Option<&Type>> = match ret_ty {
                Some(Type::Tuple(items)) => items.iter().map(Some).collect(),
                _ => vec![ret_ty],
            };
            for (i, value) in values.iter().enumerate() {
                let expected = elem_tys
                    .get(i)
                    .and_then(|ty| ty.map(|ty| gen_expr_test_typed(value, entity, ty, let_types)))
                    .or_else(|| gen_expr_test(value, entity))
                    .unwrap_or_else(|| "0".to_string());
                let (lhs, rhs) = if compares_as_uint(entity, elem_tys.get(i).copied().flatten(), value) {
                    (
                        format!("uint256(_ret_{}_{})", n, i),
                        format!("uint256({})", expected),
                    )
                } else {
                    (format!("_ret_{}_{}", n, i), expected)
                };
                out.push_str(&assert_eq_line(
                    entity,
                    elem_tys.get(i).copied().flatten(),
                    &lhs,
                    &rhs,
                    &format!("test '{test_name}': return[{i}] mismatch"),
                ));
            }
        }
        PendingReturn::Lens(path, value) => {
            // A tuple return is already destructured into `_ret_N_i` locals
            // by `gen_call`; the lens head picks one of them.
            let (local, rest, base_ty) = match (path.first(), ret_ty) {
                (Some(PathSegment::TupleIndex(i)), Some(Type::Tuple(items))) => {
                    (format!("_ret_{}_{}", n, i), &path[1..], items.get(*i))
                }
                _ => (format!("_ret_{}", n), &path[..], ret_ty),
            };
            let lens_ty = if rest.is_empty() { base_ty } else { None };
            let expected = lens_ty
                .map(|ty| gen_expr_test_typed(value, entity, ty, let_types))
                .or_else(|| gen_expr_test(value, entity))
                .unwrap_or_else(|| "0".to_string());
            let ctx = super::solidity::active_ctx();
            let (accessor, reached_ty, scope) = gen_path_accessor_typed_with_ty(&local, base_ty, rest, entity, &ctx);
            if compares_as_uint(scope, reached_ty.as_ref(), value) {
                out.push_str(&format!(
                    "        assertEq(uint256({}), uint256({}), \"test '{}': return lens mismatch\");\n",
                    accessor, expected, test_name
                ));
            } else {
                // The reached type picks the comparison: forge-std has no
                // overload for e.g. `uint64[]`.
                out.push_str(&assert_eq_line(
                    scope,
                    reached_ty.as_ref(),
                    &accessor,
                    &expected,
                    &format!("test '{test_name}': return lens mismatch"),
                ));
            }
        }
    }
}

fn gen_expect_emit(
    entity: &Entity,
    program: &Program,
    event_name: &str,
    args: &[Expr],
    let_types: Option<&HashMap<String, String>>,
    out: &mut String,
) {
    // Entity events live inside the contract (`T.Moved`); program-scope
    // events are file-level declarations and are emitted unqualified.
    let (qualifier, decl) = match (
        entity.events.iter().find(|e| e.name == event_name),
        program.events.iter().find(|e| e.name == event_name),
    ) {
        (Some(d), _) => (format!("{}.", entity.name), Some(d)),
        (None, Some(d)) => (String::new(), Some(d)),
        (None, None) => (format!("{}.", entity.name), None),
    };
    let rendered: Vec<String> = args
        .iter()
        .enumerate()
        .map(|(i, a)| match decl.and_then(|d| d.params.get(i)) {
            Some(p) => gen_expr_test_typed(a, entity, &p.ty, let_types),
            None => match let_types {
                Some(types) => gen_expr_test_with_param_types(a, entity, types),
                None => gen_expr_test(a, entity).unwrap_or_else(|| "0".to_string()),
            },
        })
        .collect();
    out.push_str("        vm.expectEmit(true, true, true, true);\n");
    out.push_str(&format!(
        "        emit {}{}({});\n",
        qualifier,
        event_name,
        rendered.join(", ")
    ));
}

/// The record `ty` names in `entity`, and the scope its fields are named in.
fn state_record<'a>(entity: &'a Entity, ctx: &'a EvmCtx, ty: &Type) -> Option<(&'a Record, &'a Entity)> {
    let Type::Simple(name) = ty else { return None };
    let scope = declaring_scope(entity, name, ctx);
    scope.records.iter().find(|r| &r.name == name).map(|r| (r, scope))
}

fn state_is_plain_enum(entity: &Entity, ctx: &EvmCtx, ty: &Type) -> bool {
    let Type::Simple(name) = ty else { return false };
    match entity.enums.iter().find(|e| &e.name == name) {
        Some(d) => !super::solidity::core::state::is_payload_enum(d),
        None => ctx.lookup_enum(name).is_some() && !ctx.is_payload_enum_named(name),
    }
}

/// The payload enum `ty` names in `entity`, and the scope its payloads are
/// named in.
fn state_payload_enum<'a>(entity: &'a Entity, ctx: &'a EvmCtx, ty: &Type) -> Option<(&'a EnumDecl, &'a Entity)> {
    let Type::Simple(name) = ty else { return None };
    let scope = declaring_scope(entity, name, ctx);
    let decl = scope.enums.iter().find(|e| &e.name == name)?;
    super::solidity::core::state::is_payload_enum(decl).then_some((decl, scope))
}

fn option_inner(ty: &Type) -> Option<&Type> {
    match ty {
        Type::Generic(n, ps) if n == "Option" && ps.len() == 1 => Some(&ps[0]),
        _ => None,
    }
}

fn map_kv(ty: &Type) -> Option<(&Type, &Type)> {
    match ty {
        Type::Generic(n, ps) if n == "HashMap" && ps.len() == 2 => Some((&ps[0], &ps[1])),
        _ => None,
    }
}

/// One Solidity read of a member position: either a public-getter call
/// (whose struct results come back as a tuple) or a plain value.
enum StateRead {
    Getter(String),
    Value(String),
}

struct StateCmp<'a> {
    entity: &'a Entity,
    ctx: EvmCtx,
    test_name: &'a str,
    member: &'a str,
    let_types: Option<&'a HashMap<String, String>>,
}

impl StateCmp<'_> {
    fn fresh(&self, out: &str) -> String {
        format!("_st_{}", out.matches(" _st_").count())
    }

    fn sol_ty(&self, scope: &Entity, ty: &Type) -> String {
        harness_sol_type(scope, ty, true)
    }

    fn assert_eq(&self, lhs: &str, rhs: &str, out: &mut String) {
        out.push_str(&format!(
            "        assertEq({}, {}, \"test '{}': {} mismatch\");\n",
            lhs, rhs, self.test_name, self.member
        ));
    }

    /// A value compared whole, by the comparison its type has.
    fn assert_whole(&self, scope: &Entity, ty: &Type, lhs: &str, rhs: &str, out: &mut String) {
        let msg = format!("test '{}': {} mismatch", self.test_name, self.member);
        out.push_str(&assert_eq_line(scope, Some(ty), lhs, rhs, &msg));
    }

    /// The payload enum a public getter returns field by field, rebuilt from
    /// locals. Rule T39 refuses an enum with a `Vec` payload, which the
    /// getter leaves out.
    fn rebuild_enum(&self, call: &str, decl: &EnumDecl, scope: &Entity, ty: &Type, out: &mut String) -> String {
        let base = self.fresh(out);
        let sol = harness_sol_type(scope, ty, false);
        let mut locals = vec![format!("{sol}_Tag {base}_tag")];
        let mut fields = vec![format!("tag: {base}_tag")];
        for v in &decl.variants {
            for (i, fty) in v.fields.iter().enumerate() {
                let field = super::solidity::core::state::payload_enum_field_name(decl, &v.name, i);
                locals.push(format!("{} {base}_{field}", self.sol_ty(scope, fty)));
                fields.push(format!("{field}: {base}_{field}"));
            }
        }
        out.push_str(&format!("        ({}) = {call};\n", locals.join(", ")));
        format!("{sol}({{{}}})", fields.join(", "))
    }

    /// Bind field `want` of a struct getter to a local. The getter returns
    /// one tuple slot per field except array and mapping fields.
    fn destructure(&self, call: &str, rec: &Record, scope: &Entity, want: &str, out: &mut String) -> String {
        let local = format!("{}_{}", self.fresh(out), want);
        let slots: Vec<String> = rec
            .fields
            .iter()
            .filter(|f| !matches!(&f.ty, Type::Generic(n, _) if n == "Vec" || n == "HashMap"))
            .map(|f| {
                if f.name == want {
                    format!("{} {}", self.sol_ty(scope, &f.ty), local)
                } else {
                    String::new()
                }
            })
            .collect();
        out.push_str(&format!("        ({}) = {};\n", slots.join(", "), call));
        local
    }

    /// Compare the value `read` of type `ty`, as `scope` names it.
    fn emit(&self, read: StateRead, scope: &Entity, ty: &Type, rest: &[PathSegment], expected: &Expr, out: &mut String) {
        if let Some((key_ty, val_ty)) = map_kv(ty) {
            let StateRead::Getter(call) = &read else {
                self.assert_eq(&read_text(&read), &gen_expr_test(expected, self.entity).unwrap_or_default(), out);
                return;
            };
            let with_key = |k: &Expr| {
                let key = gen_expr_test_typed(k, self.entity, key_ty, self.let_types);
                if call.ends_with("()") {
                    format!("{}{})", &call[..call.len() - 1], key)
                } else {
                    format!("{}, {})", &call[..call.len() - 1], key)
                }
            };
            match (rest.first(), &expected.kind) {
                (Some(PathSegment::Index(k)), _) => {
                    self.emit(StateRead::Getter(with_key(k)), scope, val_ty, &rest[1..], expected, out)
                }
                (None, ExprKind::RecordConstruct(n, pairs)) if n == "__HashMap" => {
                    for (k, v) in pairs {
                        let getter = match spec_frame_print_map_key(expected, k) {
                            Some(key) if call.ends_with("()") => format!("{}{key})", &call[..call.len() - 1]),
                            Some(key) => format!("{}, {key})", &call[..call.len() - 1]),
                            None => with_key(&crate::ast::decode_test_map_key(k)),
                        };
                        self.emit(StateRead::Getter(getter), scope, val_ty, &[], v, out);
                    }
                }
                _ => self.assert_eq(call, &gen_expr_test(expected, self.entity).unwrap_or_default(), out),
            }
            return;
        }
        if let Some((rec, inner)) = state_record(scope, &self.ctx, ty) {
            if let Some(PathSegment::Field(f)) = rest.first() {
                let fty = rec.fields.iter().find(|x| &x.name == f).map(|x| x.ty.clone());
                if let Some(fty) = fty {
                    let value = match read {
                        StateRead::Getter(call) => self.destructure(&call, rec, inner, f, out),
                        StateRead::Value(v) => format!("{}.{}", v, sol_field_ident(f)),
                    };
                    self.emit(StateRead::Value(value), inner, &fty, &rest[1..], expected, out);
                    return;
                }
            }
        }
        if !rest.is_empty() {
            let base = read_text(&read);
            let accessor = gen_path_accessor(&base, rest, self.entity);
            let rhs = gen_expr_test(expected, self.entity).unwrap_or_else(|| "0".to_string());
            self.assert_eq(&accessor, &rhs, out);
            return;
        }
        if let Some(inner) = option_inner(ty) {
            let (tag, payload, whole) = match read {
                StateRead::Getter(call) => {
                    let base = self.fresh(out);
                    let carrier = harness_sol_type(scope, ty, false);
                    let some_slot = if matches!(&expected.kind, ExprKind::None) {
                        String::new()
                    } else {
                        format!("{} {base}_some", self.sol_ty(scope, inner))
                    };
                    out.push_str(&format!(
                        "        ({carrier}_Tag {base}_tag, {some_slot}) = {call};\n",
                    ));
                    let whole = format!("{carrier}({{tag: {base}_tag, some_0: {base}_some}})");
                    (format!("{base}_tag"), format!("{base}_some"), whole)
                }
                StateRead::Value(v) => (format!("{v}.tag"), format!("{v}.some_0"), v),
            };
            match &expected.kind {
                ExprKind::None => self.assert_eq(&format!("uint256({tag})"), "0", out),
                ExprKind::Some(v) => {
                    self.assert_eq(&format!("uint256({tag})"), "1", out);
                    self.emit(StateRead::Value(payload), scope, inner, &[], v, out);
                }
                _ => {
                    let rhs = gen_expr_test_typed(expected, self.entity, ty, self.let_types);
                    self.assert_whole(scope, ty, &whole, &rhs, out);
                }
            }
            return;
        }
        let expected_sol = gen_expr_test_typed(expected, self.entity, ty, self.let_types);
        if let Some((decl, inner)) = state_payload_enum(scope, &self.ctx, ty) {
            let actual = match &read {
                StateRead::Getter(call) => self.rebuild_enum(call, decl, inner, ty, out),
                StateRead::Value(v) => v.clone(),
            };
            self.assert_whole(scope, ty, &actual, &expected_sol, out);
            return;
        }
        let actual = read_text(&read);
        if state_is_plain_enum(scope, &self.ctx, ty) || matches!(&expected.kind, ExprKind::EnumVariant(_, _)) {
            self.assert_eq(&format!("uint256({actual})"), &format!("uint256({expected_sol})"), out);
        } else if matches!(read, StateRead::Value(_)) && state_record(scope, &self.ctx, ty).is_some() {
            self.assert_whole(scope, ty, &actual, &expected_sol, out);
        } else {
            self.assert_eq(&actual, &expected_sol, out);
        }
    }
}

fn read_text(read: &StateRead) -> String {
    match read {
        StateRead::Getter(s) | StateRead::Value(s) => s.clone(),
    }
}

/// Lower `expect state { path: v, ... }` against the contract's public
/// getters: map keys become getter arguments, struct getters (records,
/// `Option`) are destructured, and expected values are typed from the
/// member's declared type.
fn gen_expect_state(
    entity: &Entity,
    fields: &[(FieldPath, Expr)],
    var_name: &str,
    test_name: &str,
    let_types: Option<&HashMap<String, String>>,
    out: &mut String,
) {
    for (_, v) in fields {
        prehost(v, out);
    }
    for (path, expected_value) in fields {
        let Some(PathSegment::Field(field_name)) = path.first() else {
            continue;
        };
        let cmp = StateCmp {
            entity,
            ctx: active_ctx(),
            test_name,
            member: field_name,
            let_types,
        };
        match entity.members.iter().find(|m| &m.name == field_name) {
            Some(member) => cmp.emit(
                StateRead::Getter(format!("{}.{}()", var_name, field_name)),
                entity,
                &member.ty,
                &path[1..],
                expected_value,
                out,
            ),
            None => {
                let expected =
                    gen_expr_test(expected_value, entity).unwrap_or_else(|| "0".to_string());
                let accessor = gen_path_accessor(&format!("{}.{}()", var_name, field_name), &path[1..], entity);
                cmp.assert_eq(&accessor, &expected, out);
            }
        }
    }
}

/// An effect pattern's destination or message operand at type `ty`. One that needs
/// evaluation-order statements (a fallible index, a checked conversion) prints
/// them to `out` first, in operand order; a revert there fails the test.
fn effect_operand(a: &Expr, entity: &Entity, ty: &Type, let_types: &HashMap<String, String>, out: &mut String) -> String {
    match spec_frame_print_lines_in(a, true) {
        Some((lines, v)) if !lines.is_empty() => {
            for l in lines {
                out.push_str(&format!("        {l}\n"));
            }
            let sol = sol_type_entity(entity, ty, false, &active_ctx());
            // An elementary operand converts to the parameter's width.
            let elementary = sol.starts_with("uint") || sol.starts_with("int") || sol == "address";
            if elementary {
                format!("{sol}({v})")
            } else {
                v
            }
        }
        _ => gen_expr_test_typed(a, entity, ty, Some(let_types)),
    }
}

/// `expect effects` on Foundry: the callee invocation's direct outgoing calls
/// equal the expected list in order and count, `..` matching any run. The
/// state diff spans exactly the call. STATICCALLs to the factory are its
/// `predict*` views, not effects. A reverted invocation commits none.
#[allow(clippy::too_many_arguments)]
fn gen_effect_observation(
    program: &Program,
    entity: &Entity,
    elements: &[TestEffectElement],
    callee_var: &str,
    reverted: bool,
    step: usize,
    nth: usize,
    let_types: &HashMap<String, String>,
    out: &mut String,
) {
    // One state diff per call: every `expect effects` after it reads the
    // same trace; each gets its own locals.
    let t = format!("_eff{step}_trace");
    if nth == 0 {
        out.push_str(&format!("        VmSafe.AccountAccess[] memory {t} = vm.stopAndReturnStateDiff();\n"));
    }
    let concrete = elements.iter().any(|e| matches!(e, TestEffectElement::Effect(_)));
    if reverted {
        if concrete {
            out.push_str("        assertTrue(false, \"effect mismatch: a reverted call commits no effects\");\n");
        }
        return;
    }
    let p = if nth == 0 { format!("_eff{step}") } else { format!("_eff{step}_{nth}") };
    let subject = format!("address({callee_var})");
    let factory = format!("address({CAMBRIAN_FACTORY_VAR})");
    let kind = |i: &str, k: &str| format!("{t}[{i}].kind == VmSafe.AccountAccessKind.{k}");
    out.push_str("        {\n");
    out.push_str(&format!("        uint64 {p}_depth = type(uint64).max;\n        bool {p}_reverted;\n"));
    out.push_str(&format!(
        "        for (uint256 {p}_k; {p}_k < {t}.length; ++{p}_k) {{\n            if ({t}[{p}_k].account == {subject} && ({} || {} || {})) {{\n                if ({t}[{p}_k].depth < {p}_depth) {{ {p}_depth = {t}[{p}_k].depth; {p}_reverted = {t}[{p}_k].reverted; }}\n                else if ({t}[{p}_k].depth == {p}_depth) {{ {p}_reverted = {p}_reverted || {t}[{p}_k].reverted; }}\n            }}\n        }}\n",
        kind(&format!("{p}_k"), "Call"), kind(&format!("{p}_k"), "StaticCall"), kind(&format!("{p}_k"), "Create"),
    ));
    out.push_str(&format!("        assertTrue({p}_depth != type(uint64).max, \"effect mismatch: missing invocation frame\");\n"));
    let k = format!("{p}_k");
    let outgoing = ["Call", "StaticCall", "Create", "DelegateCall", "CallCode", "SelfDestruct"]
        .iter().map(|x| kind(&k, x)).collect::<Vec<_>>().join(" || ");
    out.push_str(&format!(
        "        VmSafe.AccountAccess[] memory {p}_list = new VmSafe.AccountAccess[]({t}.length);\n        uint256 {p}_n;\n        for (uint256 {k}; {k} < {t}.length; ++{k}) {{\n            if ({t}[{k}].accessor == {subject} && {t}[{k}].depth == {p}_depth + 1 && !{p}_reverted && !{t}[{k}].reverted\n                && ({outgoing}) && !({t}[{k}].account == {factory} && {})) {{\n                {p}_list[{p}_n++] = {t}[{k}];\n            }}\n        }}\n",
        kind(&k, "StaticCall"),
    ));
    out.push_str(&format!("        bool[] memory {p}_reach = new bool[]({p}_n + 1);\n        {p}_reach[0] = true;\n"));
    let addr_ty = Type::Simple("address".to_string());
    for (n, element) in elements.iter().enumerate() {
        let TestEffectElement::Effect(effect) = element else {
            out.push_str(&format!(
                "        for (uint256 {p}_c = 1; {p}_c <= {p}_n; ++{p}_c) {{ {p}_reach[{p}_c] = {p}_reach[{p}_c] || {p}_reach[{p}_c - 1]; }}\n"
            ));
            continue;
        };
        let at = format!("{p}_list[{p}_c - 1]");
        let (account, data) = match effect {
            TestEffect::Send { message, args, dest, .. } => {
                let dest_sol = effect_operand(dest, entity, &addr_ty, let_types, out);
                let data = message.as_ref().map(|message| {
                    let target = crate::analysis::send_target::effect_message(program, dest, message, args.len())
                        .expect("X02 admits only resolvable effect messages");
                    let owner = match &target {
                        crate::analysis::send_target::EffectMessage::Entity(e, _) => e.name.clone(),
                        crate::analysis::send_target::EffectMessage::Extern(x, _) if x.solidity_import.is_some() => x.name.clone(),
                        crate::analysis::send_target::EffectMessage::Extern(x, _) => format!("I{}", x.name),
                    };
                    let operands: Vec<String> = args.iter().zip(target.param_types())
                        .map(|(a, ty)| effect_operand(a, entity, &ty, let_types, out)).collect();
                    format!("abi.encodeCall({owner}.{}, ({}))", sol_sanitize_ident(message), operands.join(", "))
                });
                (dest_sol, data)
            }
            TestEffect::Deploy { entity: target, args, .. } => {
                let target = program.entities.iter().find(|e| &e.name == target)
                    .expect("X02 admits only deploy effects of program entities");
                let operands: Vec<String> = args.iter().zip(deployment_argument_types(target))
                    .map(|(a, ty)| effect_operand(a, entity, &ty, let_types, out)).collect();
                let data = format!("abi.encodeCall(CambrianFactory.{}, ({}))",
                    factory_deploy_fn_name(&target.name), operands.join(", "));
                (factory.clone(), Some(data))
            }
            TestEffect::PlatformEffect { .. } => unreachable!("E11 refuses platform effects on EVM"),
        };
        let account_local = format!("{p}_{n}_to");
        out.push_str(&format!("        address {account_local} = {account};\n"));
        let mut predicate = format!(
            "{at}.account == {account_local} && ({at}.kind == VmSafe.AccountAccessKind.Call || {at}.kind == VmSafe.AccountAccessKind.StaticCall)"
        );
        if let Some(data) = data {
            let data_local = format!("{p}_{n}_data");
            out.push_str(&format!("        bytes memory {data_local} = {data};\n"));
            predicate.push_str(&format!(" && keccak256({at}.data) == keccak256({data_local})"));
        }
        out.push_str(&format!(
            "        for (uint256 {p}_c = {p}_n; {p}_c > 0; --{p}_c) {{ {p}_reach[{p}_c] = {p}_reach[{p}_c - 1] && ({predicate}); }}\n        {p}_reach[0] = false;\n"
        ));
    }
    out.push_str(&format!(
        "        assertTrue({p}_reach[{p}_n], \"effect mismatch: destination, message, order or count\");\n        }}\n"
    ));
}

/// `gen_path_accessor` with the base type known: `.len` on a `Vec` is the
/// array's `.length`.
/// It also returns the declared type the path reaches, when every segment
/// keeps one, and the scope that type is named in.
fn gen_path_accessor_typed_with_ty<'a>(
    base: &str,
    ty: Option<&Type>,
    path: &[PathSegment],
    entity: &'a Entity,
    ctx: &'a EvmCtx,
) -> (String, Option<Type>, &'a Entity) {
    let mut scope = entity;
    let mut acc = base.to_string();
    let mut cur = ty.cloned();
    for (i, seg) in path.iter().enumerate() {
        match (seg, &cur) {
            (PathSegment::Field(f), Some(Type::Generic(g, _))) if f == "len" && g == "Vec" => {
                acc = format!("{}.length", acc);
                cur = None;
            }
            (PathSegment::Index(_), Some(Type::Generic(g, ps))) if g == "Vec" && ps.len() == 1 => {
                acc = gen_path_accessor(&acc, &path[i..=i], entity);
                cur = Some(ps[0].clone());
            }
            // A record field keeps its declared type, so a later `.len` on a
            // `Vec` field still prints Solidity's `.length`.
            (PathSegment::Field(f), Some(Type::Simple(name))) => {
                scope = declaring_scope(scope, name, ctx);
                let field_ty = scope
                    .records
                    .iter()
                    .find(|r| &r.name == name)
                    .and_then(|r| r.fields.iter().find(|fd| &fd.name == f))
                    .map(|fd| fd.ty.clone());
                match field_ty {
                    Some(t) => {
                        acc = format!("{}.{}", acc, sol_field_ident(f));
                        cur = Some(t);
                    }
                    None => return (gen_path_accessor(&acc, &path[i..], entity), None, entity),
                }
            }
            _ => return (gen_path_accessor(&acc, &path[i..], entity), None, entity),
        }
    }
    (acc, cur, scope)
}

fn gen_path_accessor(base: &str, path: &[PathSegment], entity: &Entity) -> String {
    let mut result = base.to_string();
    for seg in path {
        match seg {
            PathSegment::Field(name) => {
                result = format!("{}.{}", result, sol_field_ident(name));
            }
            PathSegment::Index(expr) => {
                let idx = gen_expr_test(expr, entity).unwrap_or_else(|| "0".to_string());
                result = format!("{}[{}]", result, idx);
            }
            PathSegment::TupleIndex(i) => {
                result = format!("{}.{}", result, i);
            }
        }
    }
    result
}

/// Emit the per-call trace-counter updates for a Foundry handler action.
/// `route` is `Some(name)` for a real action wrapper, `None` for the
/// synthetic `advanceTime` action (which advances `_traceLen` and clears
/// every `lastWas` flag, since `advanceTime` is not a declared route).
fn emit_trace_counter_bump(
    trace_feat: &crate::codegen::test_backend::TraceFeatures,
    action_routes: &[String],
    route: Option<&str>,
    out: &mut String,
) {
    if trace_feat.uses_length {
        out.push_str("        _traceLen++;\n");
    }
    if let Some(route) = route {
        if trace_feat.counted.iter().any(|r| r == route) {
            out.push_str(&format!("        _traceCount_{}++;\n", route));
        }
    }
    if trace_feat.uses_last {
        for r in action_routes {
            let val = if route == Some(r.as_str()) {
                "true"
            } else {
                "false"
            };
            out.push_str(&format!("        _traceLast_{} = {};\n", r, val));
        }
    }
}

fn gen_invariant_file(
    entity: &Entity,
    inv: &InvariantDecl,
    _inv_cfg: &crate::project::InvariantConfig,
    deterministic: bool,
    program: &Program,
    project_name: Option<&str>,
) -> String {
    if project_name.is_none() {
        return format!(
            "// SPDX-License-Identifier: UNLICENSED\npragma solidity ^0.8.24;\n// invariant '{}' skipped: harness requires project_name (CambrianFactory deploy)\n",
            inv.name
        );
    }
    assert!(
        deterministic,
        "invariant factory harness requires deterministic_addresses"
    );
    let inv_name = sanitize_test_name(&inv.name);
    let handler_name = format!("{}Handler_{}", entity.name, inv_name);
    let test_name = format!("Invariant_{}_{}_Test", entity.name, inv_name);
    let var_name = entity_var_name(&entity.name);

    let mut out = String::new();
    out.push_str("// SPDX-License-Identifier: UNLICENSED\n");
    out.push_str("pragma solidity ^0.8.24;\n\n");
    out.push_str("import \"forge-std/Test.sol\";\n");
    out.push_str("import \"forge-std/StdInvariant.sol\";\n");
    let init_state = inv.init_state();
    let siblings: &[(&str, &str)] = &[];
    emit_deterministic_project_import(project_name.unwrap(), &mut out);
    out.push_str(&format!("import \"../src/{}.sol\";\n\n", entity.name));


    // Trace-aware accessors (`trace::length` / `count` / `lastWas`) —
    // backed by handler-storage counters maintained per action call.
    let trace_feat = crate::codegen::test_backend::scan_invariant_trace_features(inv);
    let action_routes: Vec<String> = {
        let mut v: Vec<String> = Vec::new();
        for a in &inv.actions {
            if !v.contains(&a.route) {
                v.push(a.route.clone());
            }
        }
        v
    };

    let single_instances: HashMap<String, String> =
        inv.instances.iter().map(|i| (i.name.clone(), var_name.clone())).collect();
    let handler_frame = SpecActiveGuard::begin_invariant(
        inv,
        &entity.name,
        &var_name,
        single_instances.clone(),
        invariant_frame_names(inv, &|_| var_name.clone(), &|t| t.to_owned()),
        "",
    );
    let sends_value = crate::platform_throw::context_may_send_value(&inv.context);
    let handler_value = trace_value_context(sends_value.then(|| TRACE_VALUE.to_string()));

    // Handler contract — wraps each action and applies bound/assume.
    out.push_str(&format!("contract {} is Test {{\n", handler_name));
    out.push_str(&format!("    {} public {};\n", entity.name, var_name));
    gen_entity_test_constants(entity, &mut out);

    // `track { let name = expr; ... }` -- handler-state snapshot fields.
    for binding in &inv.track {
        // Snapshot bindings reference SUT state; use uint256 as the
        // safe default until we have an explicit type-inference hook.
        out.push_str(&format!("    uint256 public {};\n", binding.name));
    }

    // Trace-state counters / flags (only the referenced ones).
    if trace_feat.uses_length {
        out.push_str("    uint256 public _traceLen;\n");
    }
    for r in &trace_feat.counted {
        out.push_str(&format!("    uint256 public _traceCount_{};\n", r));
    }
    if trace_feat.uses_last {
        for r in &action_routes {
            out.push_str(&format!("    bool public _traceLast_{};\n", r));
        }
    }

    emit_handler_cam_wire_single(entity, &var_name, inv, &mut out);

    // `derived` view queries -- pure helpers callable from `check`.
    for q in &inv.derived {
        let q_params: Vec<String> = q
            .params
            .iter()
            .map(|p| {
                format!(
                    "{} {}",
                    harness_sol_type(entity, &p.ty, true),
                    test_local(&p.name)
                )
            })
            .collect();
        let ret_ty = harness_sol_type(entity, &q.return_type, false);
        out.push_str(&format!(
            "\n    function {}({}) public view returns ({}) {{\n",
            q.name,
            q_params.join(", "),
            ret_ty,
        ));
        for step in &q.body {
            if let TestStep::Let { name, ty: _, value } = step {
                let v_subst = invariant_position(value, &mut out);
                out.push_str(&format!("        {} {} = {};\n", ret_ty, test_local(name), v_subst));
            }
        }
        let retval_subst = invariant_position(&q.return_value, &mut out);
        out.push_str(&format!("        return {};\n", retval_subst));
        out.push_str("    }\n");
    }

    for action in &inv.actions {
        let route = entity.routes.iter().find(|r| r.name == action.route);
        let params: Vec<String> = action
            .params
            .iter()
            .map(|p| {
                format!(
                    "{} {}",
                    harness_sol_type(entity, &p.ty, true),
                    test_local(&p.name)
                )
            })
            .collect();
        let handler_fn = invariant_handler_action_fn(entity, &action.route);
        out.push_str(&format!(
            "\n    function {}({}) public {{\n",
            handler_fn,
            params.join(", "),
        ));

        // Apply per-action body steps. Computed bounds (`bound x in
        // 0..pair.totalAssets()`) thread through `substitute_member_accessors`
        // so a bound expression can reference SUT members or handler
        // snapshot bindings.
        let sends_value = action_sends_value(inv, entity, &action.route);
        {
            let _value = trace_value_context(sends_value.then(|| TRACE_VALUE.to_string()));
            emit_action_body_steps(entity, &action.params, &action.body, trace_feat.uses_length, &mut out);
        }

        // Forward call. `fail_on_revert == false` wraps the call in
        // `try/catch` so reverts terminate this action without taking
        // down the run (the same behaviour the runner config asks for,
        // but enforced at the call site for clarity).
        let arg_names: Vec<String> = action.params.iter().map(|p| test_local(&p.name)).collect();
        let _ = route;
        // Forward the rotated sender into the entity. `targetSender`
        // only chooses who calls the *handler*; without a prank the
        // entity sees the handler's own address as `msg.sender`, so
        // `senders { … }` names a set the contract never observes. Any
        // guard of the shape `msg::sender == m_owner` then rejects every
        // call, every action reverts into the `try/catch` above, and the
        // invariant holds over a run in which nothing happened.
        //
        // Emitted only when the invariant declares a sender set or pins
        // `ctx { msg::sender }`: those are the cases where the author stated
        // an intent the lowering has to honour. With neither, Foundry picks
        // arbitrary addresses and the handler's own identity is as good as
        // any.
        let sender = action_sender(inv, entity);
        if sends_value {
            fund_trace_value(sender.as_deref().unwrap_or("address(this)"), &mut out);
        }
        if let Some(sender) = &sender {
            out.push_str(&format!("        vm.prank({sender});\n"));
        }
        if is_init_route_call(entity, &action.route) {
            out.push_str("        // init route: entity already constructed in setUp\n");
        } else {
            let on_revert = match (inv.fail_on_revert, trace_feat.uses_length) {
                (true, _) => OnRevert::Bubble,
                (false, false) => OnRevert::Return,
                (false, true) => OnRevert::ReturnTaken,
            };
            out.push_str(&route_call_stmt(&var_name, &action.route, &trace_value_modifier(sends_value), &arg_names.join(", "), on_revert));
        }
        emit_trace_counter_bump(&trace_feat, &action_routes, Some(&action.route), &mut out);
        out.push_str("    }\n");
    }

    // `with_time` -- synthetic `advanceTime(uint256 secs)` action.
    if inv.with_time {
        out.push_str("\n    function advanceTime(uint256 secs) public {\n");
        out.push_str("        vm.warp(vm.getBlockTimestamp() + secs);\n");
        out.push_str("        vm.roll(vm.getBlockNumber() + 1);\n");
        emit_trace_counter_bump(&trace_feat, &action_routes, None, &mut out);
        out.push_str("    }\n");
    }

    out.push_str("}\n\n");

    drop(handler_value);
    let _test_value = trace_value_context(sends_value.then(|| format!("_handler.{TRACE_VALUE}()")));
    drop(handler_frame);
    let _test_frame = SpecActiveGuard::begin_invariant(
        inv,
        &entity.name,
        &var_name,
        single_instances,
        invariant_frame_names(inv, &|_| var_name.clone(), &|t| format!("_handler.{t}()")),
        "_handler",
    );
    let _addresses = AddressChecksGuard::begin(&entity.name, true);

    let harnessed = emit_cam_harness_contracts(program, inv, &mut out);

    // Test contract.
    out.push_str(&format!(
        "contract {} is StdInvariant, Test {{\n",
        test_name
    ));
    out.push_str(&format!("    {} internal {};\n", entity.name, var_name));
    out.push_str(&format!("    {} internal _handler;\n", handler_name));
    emit_cambrian_factory_field(&mut out);
    gen_entity_test_constants(entity, &mut out);
    out.push_str("    function setUp() public {\n");
    // U4-4c: handler-first — `address(_handler)` is known before factory.deploy*.
    emit_cambrian_factory_new(&mut out);
    out.push_str(&format!("        _handler = new {}();\n", handler_name));
    let deploy_args = invariant_factory_deploy_args(entity, init_state, inv, siblings, None, &mut out);
    emit_factory_deploy_entity(&entity.name, &var_name, &deploy_args, &mut out);
    let identities = entity.members.iter().filter(|m| m.is_identity).count();
    emit_address_checks(&entity.name, &deploy_args[..identities], &mut out);
    if harnessed.contains(&entity.name) {
        emit_cam_harness_etch(entity, &var_name, &mut out);
    }

    let leftover = leftover_init_state(entity, init_state);
    if !leftover.is_empty() {
        gen_state_init(entity, &leftover, &var_name, program, &mut out);
        // `gen_state_init` leaves map literals to the map seeder.
        gen_mapping_pin_init(entity, &leftover, &var_name, program, &HashMap::new(), &mut out);
    }

    // Forall-ized starting state (`init { m_count: * }`): seed each
    // forall field with a fuzzer-random value so the invariant is checked
    // from an arbitrary start, mirroring the Lean `∀`.
    let forall_fields = forall_dynamic_fields(entity, &inv.instances[0]);
    gen_forall_state_init(entity, &forall_fields, &var_name, "", program, &mut out);

    let wire_value = trace_value_arg(inv, entity).map(|v| format!(", {v}")).unwrap_or_default();
    out.push_str(&format!("        _handler.cam_wire({}{});\n", var_name, wire_value));

    out.push_str("        targetContract(address(_handler));\n");

    // Restrict targetSelector to the action wrappers (plus the
    // synthetic `advanceTime(uint256)` when the invariant is declared
    // `#[with_time]`).
    if !inv.actions.is_empty() || inv.with_time {
        let total = inv.actions.len() + if inv.with_time { 1 } else { 0 };
        out.push_str(&format!(
            "        bytes4[] memory selectors = new bytes4[]({});\n",
            total,
        ));
        for (i, action) in inv.actions.iter().enumerate() {
            let sig_params: Vec<String> = action
                .params
                .iter()
                .map(|p| sol_type_entity(entity, &p.ty, false, &super::solidity::active_ctx()))
                .collect();
            let handler_fn = invariant_handler_action_fn(entity, &action.route);
            out.push_str(&format!(
                "        selectors[{}] = bytes4(keccak256(\"{}({})\"));\n",
                i,
                handler_fn,
                sig_params.join(","),
            ));
        }
        if inv.with_time {
            out.push_str(&format!(
                "        selectors[{}] = bytes4(keccak256(\"advanceTime(uint256)\"));\n",
                inv.actions.len(),
            ));
        }
        out.push_str("        targetSelector(FuzzSelector({addr: address(_handler), selectors: selectors}));\n");
    }

    // Optional sender pool. G-U7: `gen_expr` already lowers
    // address-shaped hex literals as `address(uint160(...))`, so the
    // raw expression is a valid `targetSender(...)` argument.
    if !inv.senders.is_empty() {
        for s in &inv.senders {
            let s_str = gen_address_expr_test(s, entity);
            out.push_str(&format!("        targetSender({});\n", s_str));
        }
    }

    // `ctx { ... }` -- blockchain/context params (warp / targetSender).
    gen_invariant_foundry_ctx(
        &inv.context,
        entity,
        super::invariant_harness::has_explicit_deploy(inv),
        &mut out,
    );

    // `exclude senders { ... }` -> excludeSender(...).
    for s in &inv.exclude_senders {
        let s_str = gen_address_expr_test(s, entity);
        out.push_str(&format!("        excludeSender({});\n", s_str));
    }

    // `exclude selectors { name1, name2 }` -> excludeSelector via a
    // FuzzSelector targeting the handler. We emit one
    // FuzzSelector with all the bytes4 signatures of the named action
    // wrappers.
    if !inv.exclude_selectors.is_empty() {
        out.push_str(&format!(
            "        bytes4[] memory excluded = new bytes4[]({});\n",
            inv.exclude_selectors.len(),
        ));
        for (i, name) in inv.exclude_selectors.iter().enumerate() {
            // Resolve to the action's parameter signature (or the
            // builtin `advanceTime(uint256)` when `with_time` is on).
            let sig_params = if let Some(action) = inv.actions.iter().find(|a| &a.route == name) {
                action
                    .params
                    .iter()
                    .map(|p| sol_type_entity(entity, &p.ty, false, &super::solidity::active_ctx()))
                    .collect::<Vec<_>>()
                    .join(",")
            } else if name == "advanceTime" {
                "uint256".to_string()
            } else {
                String::new()
            };
            let handler_fn = if let Some(action) = inv.actions.iter().find(|a| &a.route == name) {
                invariant_handler_action_fn(entity, &action.route)
            } else {
                name.clone()
            };
            out.push_str(&format!(
                "        excluded[{}] = bytes4(keccak256(\"{}({})\"));\n",
                i, handler_fn, sig_params,
            ));
        }
        out.push_str("        excludeSelector(FuzzSelector({addr: address(_handler), selectors: excluded}));\n");
    }

    out.push_str("    }\n");

    let tag_suffix = inv
        .tag
        .as_deref()
        .map(|t| format!("_{}", sanitize_tag_for_fn(t)))
        .unwrap_or_default();
    let revert_prefix = inv
        .tag
        .as_deref()
        .map(|t| format!("[{}] ", t))
        .unwrap_or_default();

    // One invariant_<name>_<n>() function per check clause.
    for (idx, check) in inv.checks.iter().enumerate() {
        let suffix = if inv.checks.len() == 1 {
            String::new()
        } else {
            format!("_{}", idx)
        };
        let mut check_lines = String::new();
        let cond_subst = invariant_check(program, inv, idx, check, &var_name, &mut check_lines);
        if let Some(tag) = &inv.tag {
            out.push_str(&format!("\n    /// @dev tag: {}", tag));
        } else {
            out.push('\n');
        }
        if let Some(n) = inv.runs {
            out.push_str(&format!(
                "\n    /// forge-config: default.invariant.runs = {}",
                n
            ));
        }
        if let Some(n) = inv.depth {
            out.push_str(&format!(
                "\n    /// forge-config: default.invariant.depth = {}",
                n
            ));
        }
        out.push_str(&format!(
            "\n    function invariant_{}{}{}() public view {{\n",
            inv_name, suffix, tag_suffix,
        ));
        out.push_str(&check_lines);
        out.push_str(&format!(
            "        require({}, \"{}invariant '{}' violated\");\n",
            cond_subst, revert_prefix, inv.name,
        ));
        out.push_str("    }\n");
    }

    if inv.fail_on_revert {
        out.push_str("\n    // #[fail_on_revert]: Foundry treats handler reverts as failures via foundry.toml\n");
    } else {
        out.push_str("\n    // default: handler reverts are silently skipped\n");
    }

    out.push_str("}\n");
    out
}

/// Generate a Solidity test contract for a multi-instance (`for system`)
/// invariant. The Handler stores N entity handles (one per instance), and
/// `setUp()` deploys each instance + applies its per-instance `init { ... }`.
fn gen_invariant_multi_file(
    program: &Program,
    inv: &InvariantDecl,
    _inv_cfg: &crate::project::InvariantConfig,
    deterministic: bool,
    project_name: Option<&str>,
) -> String {
    if project_name.is_none() {
        return format!(
            "// SPDX-License-Identifier: UNLICENSED\npragma solidity ^0.8.24;\n// invariant '{}' skipped: multi-entity harness requires project_name (CambrianFactory deploy)\n",
            inv.name
        );
    }
    assert!(
        deterministic,
        "multi-entity invariant factory harness requires deterministic_addresses"
    );
    let inv_name = sanitize_test_name(&inv.name);
    let handler_name = format!("Handler_{}", inv_name);
    let test_name = format!("Invariant_{}_Test", inv_name);

    // Resolve instance -> entity.
    let mut entity_for_inst: Vec<(String, &Entity)> = Vec::new();
    for inst in &inv.instances {
        if let Some(e) = program.entities.iter().find(|e| e.name == inst.entity) {
            entity_for_inst.push((inst.name.clone(), e));
        }
    }
    if entity_for_inst.len() != inv.instances.len() {
        return format!(
            "// SPDX-License-Identifier: UNLICENSED\npragma solidity ^0.8.24;\n// invariant '{}' skipped: at least one instance references an unknown entity\n",
            inv.name,
        );
    }

    // Distinct entities referenced.
    let mut seen_entities: std::collections::BTreeSet<&str> = std::collections::BTreeSet::new();
    let mut distinct_entities: Vec<&Entity> = Vec::new();
    for (_, e) in &entity_for_inst {
        if seen_entities.insert(e.name.as_str()) {
            distinct_entities.push(*e);
        }
    }

    let mut out = String::new();
    out.push_str("// SPDX-License-Identifier: UNLICENSED\n");
    out.push_str("pragma solidity ^0.8.24;\n\n");
    out.push_str("import \"forge-std/Test.sol\";\n");
    out.push_str("import \"forge-std/StdInvariant.sol\";\n");
    emit_deterministic_project_import(project_name.unwrap(), &mut out);
    for e in &distinct_entities {
        out.push_str(&format!("import \"../src/{}.sol\";\n", e.name));
    }
    out.push('\n');

    let entity_for_inst_refs: Vec<(&str, &Entity)> = entity_for_inst
        .iter()
        .map(|(n, e)| (n.as_str(), *e))
        .collect();

    let trace_feat = crate::codegen::test_backend::scan_invariant_trace_features(inv);
    let action_routes: Vec<String> = {
        let mut v: Vec<String> = Vec::new();
        for a in &inv.actions {
            if !v.contains(&a.route) {
                v.push(a.route.clone());
            }
        }
        v
    };

    let multi_instances: HashMap<String, String> =
        inv.instances.iter().map(|i| (i.name.clone(), format!("_{}", i.name))).collect();
    let multi_subject = format!("_{}", inv.instances[0].name);
    let multi_names = |track: &dyn Fn(&str) -> String| {
        invariant_frame_names(inv, &|n| format!("_{n}"), track)
    };
    let handler_frame = SpecActiveGuard::begin_invariant(
        inv,
        &inv.instances[0].entity,
        &multi_subject,
        multi_instances.clone(),
        multi_names(&|t| t.to_owned()),
        "",
    );
    let sends_value = crate::platform_throw::context_may_send_value(&inv.context);
    let handler_value = trace_value_context(sends_value.then(|| TRACE_VALUE.to_string()));
    // ---- Handler ----
    out.push_str(&format!("contract {} is Test {{\n", handler_name));
    for (inst_name, e) in &entity_for_inst {
        out.push_str(&format!("    {} public _{};\n", e.name, inst_name));
    }
    if trace_feat.uses_length {
        out.push_str("    uint256 public _traceLen;\n");
    }
    for r in &trace_feat.counted {
        out.push_str(&format!("    uint256 public _traceCount_{};\n", r));
    }
    if trace_feat.uses_last {
        for r in &action_routes {
            out.push_str(&format!("    bool public _traceLast_{};\n", r));
        }
    }
    emit_handler_cam_wire_multi(&entity_for_inst_refs, inv, &mut out);

    // Wrappers.
    for (action, wrapper_name) in inv.actions.iter().zip(multi_action_wrapper_names(inv)) {
        let entity = entity_for_inst
            .iter()
            .find(|(n, _)| n == &action.instance)
            .map(|(_, e)| *e)
            .unwrap();
        let params: Vec<String> = action
            .params
            .iter()
            .map(|p| {
                format!(
                    "{} {}",
                    harness_sol_type(entity, &p.ty, true),
                    test_local(&p.name)
                )
            })
            .collect();
        out.push_str(&format!(
            "\n    function {}({}) public {{\n",
            wrapper_name,
            params.join(", "),
        ));
        let sends_value = action_sends_value(inv, entity, &action.route);
        {
            let _value = trace_value_context(sends_value.then(|| TRACE_VALUE.to_string()));
            emit_action_body_steps(entity, &action.params, &action.body, trace_feat.uses_length, &mut out);
        }
        // As in the single-entity handler: the instance sees the caller the
        // invariant names, not the handler.
        let sender = action_sender(inv, entity);
        if sends_value {
            fund_trace_value(sender.as_deref().unwrap_or("address(this)"), &mut out);
        }
        if let Some(sender) = &sender {
            out.push_str(&format!("        vm.prank({sender});\n"));
        }
        let arg_names: Vec<String> = action.params.iter().map(|p| test_local(&p.name)).collect();
        out.push_str(&route_call_stmt(
            &format!("_{}", action.instance),
            &action.route,
            &trace_value_modifier(sends_value),
            &arg_names.join(", "),
            // A revert of the handler would undo the step's count and the time
            // its body moved.
            match (inv.fail_on_revert, trace_feat.uses_length) {
                (false, true) => OnRevert::ReturnTaken,
                (false, false) if action.body.iter().any(|s| matches!(s, TestStep::AdvanceTime { .. })) => OnRevert::Return,
                _ => OnRevert::Bubble,
            },
        ));
        emit_trace_counter_bump(&trace_feat, &action_routes, Some(&action.route), &mut out);
        out.push_str("    }\n");
    }
    out.push_str("}\n\n");

    drop(handler_value);
    let _test_value = trace_value_context(sends_value.then(|| format!("_handler.{TRACE_VALUE}()")));
    drop(handler_frame);
    let _test_frame = SpecActiveGuard::begin_invariant(
        inv,
        &inv.instances[0].entity,
        &multi_subject,
        multi_instances,
        multi_names(&|t| format!("_handler.{t}()")),
        "_handler",
    );
    let _addresses = AddressChecksGuard::begin(&inv.instances[0].entity, true);
    let harnessed = emit_cam_harness_contracts(program, inv, &mut out);
    // ---- Test contract ----
    out.push_str(&format!(
        "contract {} is StdInvariant, Test {{\n",
        test_name
    ));
    for (inst_name, e) in &entity_for_inst {
        out.push_str(&format!("    {} internal _{};\n", e.name, inst_name));
    }
    out.push_str(&format!("    {} internal _handler;\n", handler_name));
    emit_cambrian_factory_field(&mut out);
    let mut emitted_constants = HashSet::new();
    for (_, e) in &entity_for_inst {
        gen_entity_test_constants_except(e, &mut emitted_constants, &mut out);
    }
    out.push_str("    function setUp() public {\n");
    let siblings: Vec<(&str, &str)> = entity_for_inst
        .iter()
        .map(|(n, e)| (n.as_str(), e.name.as_str()))
        .collect();
    let inits: Vec<&[(String, Expr)]> = entity_for_inst
        .iter()
        .map(|(inst_name, _)| {
            inv.instances
                .iter()
                .find(|i| &i.name == inst_name)
                .map(|i| i.init.as_slice())
                .unwrap_or(&[])
        })
        .collect();
    let order = instance_deploy_order(&entity_for_inst, &inits);
    emit_cambrian_factory_new(&mut out);
    out.push_str(&format!("        _handler = new {}();\n", handler_name));
    let mut deployed = std::collections::HashSet::new();
    for &idx in &order {
        let (inst_name, e) = &entity_for_inst[idx];
        let inst_init: &[(String, Expr)] = inv
            .instances
            .iter()
            .find(|i| i.name == *inst_name)
            .map(|i| i.init.as_slice())
            .unwrap_or(&[]);
        let var_name = format!("_{}", inst_name);
        let entity_for_inst_refs: Vec<(&str, &Entity)> = entity_for_inst
            .iter()
            .map(|(n, ent)| (n.as_str(), *ent))
            .collect();
        let deploy_ctx = MultiFactoryDeployCtx {
            entity_for_inst: &entity_for_inst_refs,
            inits: &inits,
            siblings: &siblings,
            deployed: deployed.clone(),
        };
        let deploy_args =
            invariant_factory_deploy_args(e, inst_init, inv, &siblings, Some(&deploy_ctx), &mut out);
        emit_factory_deploy_entity(&e.name, &var_name, &deploy_args, &mut out);
        // The identity values just printed (an array pin is one local).
        let identities = e.members.iter().filter(|m| m.is_identity).count();
        let predict_args = deploy_args[..identities].to_vec();
        emit_factory_predict_assert(&e.name, &var_name, &predict_args, &mut out);
        emit_address_checks(&e.name, &predict_args, &mut out);
        if harnessed.contains(&e.name) {
            emit_cam_harness_etch(e, &var_name, &mut out);
        }
        deployed.insert(inst_name.clone());
    }

    // Per-instance leftover init writes (pinned + forall-randomized).
    // Ctor-owned fields were already supplied via factory.deploy* / `initialize`.
    for inst in &inv.instances {
        let entity = entity_for_inst
            .iter()
            .find(|(n, _)| n == &inst.name)
            .map(|(_, e)| *e)
            .unwrap();
        let var_name = format!("_{}", inst.name);
        let leftover = leftover_init_state(entity, &inst.init);
        if !leftover.is_empty() {
            gen_state_init(entity, &leftover, &var_name, program, &mut out);
            gen_mapping_pin_init(entity, &leftover, &var_name, program, &HashMap::new(), &mut out);
        }
        let forall_fields = forall_dynamic_fields(entity, inst);
        let prefix = format!("{}_", inst.name);
        gen_forall_state_init(entity, &forall_fields, &var_name, &prefix, program, &mut out);
    }

    let cam_wire_args: Vec<String> = entity_for_inst
        .iter()
        .map(|(n, _)| format!("_{}", n))
        .chain(trace_value_arg(inv, entity_for_inst[0].1))
        .collect();
    out.push_str(&format!(
        "        _handler.cam_wire({});\n",
        cam_wire_args.join(", ")
    ));

    out.push_str("        targetContract(address(_handler));\n");

    // Selector list.
    let targeted: Vec<_> = inv
        .actions
        .iter()
        .zip(multi_action_wrapper_names(inv))
        .filter(|(a, _)| !inv.exclude_selectors.contains(&a.route))
        .collect();
    if !targeted.is_empty() {
        out.push_str(&format!(
            "        bytes4[] memory selectors = new bytes4[]({});\n",
            targeted.len(),
        ));
        for (i, (action, wrapper_name)) in targeted.into_iter().enumerate() {
            let entity = entity_for_inst
                .iter()
                .find(|(n, _)| n == &action.instance)
                .map(|(_, e)| *e)
                .unwrap();
            let sig_params: Vec<String> = action
                .params
                .iter()
                .map(|p| sol_type_entity(entity, &p.ty, false, &super::solidity::active_ctx()))
                .collect();
            out.push_str(&format!(
                "        selectors[{}] = bytes4(keccak256(\"{}({})\"));\n",
                i,
                wrapper_name,
                sig_params.join(","),
            ));
        }
        out.push_str("        targetSelector(FuzzSelector({addr: address(_handler), selectors: selectors}));\n");
    }

    let ctx_entity = entity_for_inst
        .first()
        .map(|(_, e)| *e)
        .expect("invariant has instances");
    if !inv.senders.is_empty() {
        for s in &inv.senders {
            let s_str = gen_address_expr_test(s, ctx_entity);
            out.push_str(&format!("        targetSender({});\n", s_str));
        }
    }

    // `ctx { ... }` -- blockchain/context params (warp / targetSender).
    gen_invariant_foundry_ctx(
        &inv.context,
        ctx_entity,
        super::invariant_harness::has_explicit_deploy(inv),
        &mut out,
    );
    for s in &inv.exclude_senders {
        let s_str = gen_address_expr_test(s, ctx_entity);
        out.push_str(&format!("        excludeSender({s_str});\n"));
    }

    out.push_str("    }\n");

    let tag_suffix = inv
        .tag
        .as_deref()
        .map(|t| format!("_{}", sanitize_tag_for_fn(t)))
        .unwrap_or_default();
    let revert_prefix = inv
        .tag
        .as_deref()
        .map(|t| format!("[{}] ", t))
        .unwrap_or_default();

    // Invariant assertions.
    for (idx, check) in inv.checks.iter().enumerate() {
        let suffix = if inv.checks.len() == 1 {
            String::new()
        } else {
            format!("_{}", idx)
        };
        let mut check_lines = String::new();
        let cond_subst = invariant_check(program, inv, idx, check, "", &mut check_lines);
        if let Some(tag) = &inv.tag {
            out.push_str(&format!("\n    /// @dev tag: {}", tag));
        } else {
            out.push('\n');
        }
        if let Some(n) = inv.runs {
            out.push_str(&format!(
                "\n    /// forge-config: default.invariant.runs = {}",
                n
            ));
        }
        if let Some(n) = inv.depth {
            out.push_str(&format!(
                "\n    /// forge-config: default.invariant.depth = {}",
                n
            ));
        }
        out.push_str(&format!(
            "\n    function invariant_{}{}{}() public view {{\n",
            inv_name, suffix, tag_suffix,
        ));
        out.push_str(&check_lines);
        out.push_str(&format!(
            "        require({}, \"{}invariant '{}' violated\");\n",
            cond_subst, revert_prefix, inv.name,
        ));
        out.push_str("    }\n");
    }

    if inv.fail_on_revert {
        out.push_str("\n    // #[fail_on_revert]: Foundry treats handler reverts as failures via foundry.toml\n");
    } else {
        out.push_str("\n    // default: handler reverts are silently skipped\n");
    }

    out.push_str("}\n");
    out
}

fn is_ident_char(c: char) -> bool {
    c.is_alphanumeric() || c == '_'
}

pub(crate) fn sanitize_test_name(name: &str) -> String {
    name.chars()
        .map(|c| {
            if c.is_alphanumeric() || c == '_' {
                c
            } else {
                '_'
            }
        })
        .collect()
}

/// Turn `INV-FEE-001` into `INV_FEE_001` so it can be appended to a
/// generated test function name and discovered with
/// `forge test --match-test '*_INV_FEE_001'`.
pub(crate) fn sanitize_tag_for_fn(tag: &str) -> String {
    tag.chars()
        .map(|c| {
            if c.is_alphanumeric() || c == '_' {
                c
            } else {
                '_'
            }
        })
        .collect()
}

pub(crate) fn entity_var_name(entity_name: &str) -> String {
    let mut name = String::from("_");
    let mut first = true;
    for c in entity_name.chars() {
        if first {
            name.extend(c.to_lowercase());
            first = false;
        } else {
            name.push(c);
        }
    }
    name
}

pub(crate) fn default_value_for_type(ty: &Type) -> String {
    match ty {
        Type::Simple(name) => match name.as_str() {
            "bool" => "false".to_string(),
            "String" => "\"\"".to_string(),
            "address" => "address(0)".to_string(),
            "pubkey" => "bytes32(0)".to_string(),
            _ => "0".to_string(),
        },
        Type::TypedAddress(_) => "address(0)".to_string(),
        _ => "0".to_string(),
    }
}

#[cfg(test)]
mod helper_decl_tests {
    use super::{reachable_helpers, split_helper_defs};

    #[test]
    fn test_files_take_the_helpers_they_reach() {
        let defs = split_helper_defs(
            "// a comment\nfunction _cam_a(uint256 x) pure returns (uint256) { return _cam_b(x); }\nfunction _cam_b(uint256 x) pure returns (uint256) {\n    return x;\n}\nfunction _cam_c() pure {}\n",
        );
        let names: Vec<&str> = defs.iter().map(|(n, _)| n.as_str()).collect();
        assert_eq!(names, ["_cam_a", "_cam_b", "_cam_c"]);
        assert!(defs[0].1.starts_with("// a comment\n"));
        assert!(defs[1].1.contains("return x;"));
        let taken = |text: &str| reachable_helpers(text, &defs).into_iter().map(|(n, _)| n).collect::<Vec<_>>();
        assert_eq!(taken("assertTrue(_cam_a(1) == 1);"), ["_cam_a", "_cam_b"]);
        // A member call or a longer identifier is not a call of the helper.
        assert!(taken("x._cam_a(1); __cam_a(1); my_cam_c();").is_empty());
    }
}
