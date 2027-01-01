// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! EVM adapter — route / action / constructor / initialize emission.
//!
//! Route bodies follow **Checks → Effects → Interactions** (CEI):
//! `where`/`from` checks, then member transforms (SSTORE), then sends/deploys/calls.
//! See [`super`] module docs for the full adapter policy.

use crate::codegen::solidity::core::checked::{
    cam_self_caller_name, checked_route_printable, gen_checked_route_body, MapLayout, RouteLayout,
};
use crate::ir::checked::TypedProgram;
use crate::analysis::self_send::{collect_private_self_send_routes, entity_calls_route};
use crate::ast::{Entity, Param, Program, Route};
use std::collections::HashMap as StdHashMap;

use crate::analysis::{route_accepts_native_value, route_infer_evm_view};
use crate::codegen::solidity::core::ctx::EvmCtx;
use crate::codegen::solidity::core::scratch::EmitScratch;
use crate::codegen::solidity::core::types::*;
use std::cell::RefCell;

// ---------------------------------------------------------------------------
// Route precondition checks
// ---------------------------------------------------------------------------

/// The Solidity names of `params`, as the route body names them (see
/// `checked::route_param_names`).
pub(crate) fn route_param_spellings(entity: &Entity, params: &[Param]) -> Vec<String> {
    let members: Vec<String> = entity.members.iter().map(|m| m.name.clone()).collect();
    crate::codegen::solidity::core::checked::route_param_names(&members, params.iter().map(|p| p.name.as_str()))
}

pub(super) fn gen_params_entity(entity: &Entity, params: &[Param], ctx: &EvmCtx) -> String {
    let mut parts: Vec<String> = Vec::new();
    for (p, p_name) in params.iter().zip(route_param_spellings(entity, params)) {
        if is_mapping_type(&p.ty) {
            parts.push(format!(
                "{} storage {}",
                sol_type_entity(entity, &p.ty, false, ctx),
                p_name
            ));
            if let crate::ast::Type::Generic(_, tps) = &p.ty {
                if let Some(k_ty) = tps.first() {
                    let k_sol = sol_type(k_ty, false);
                    parts.push(format!(
                        "mapping({} => bool) storage {}_exists",
                        k_sol,
                        p_name
                    ));
                    parts.push(format!("{}[] storage {}_keys", k_sol, p_name));
                }
            }
        } else {
            parts.push(format!(
                "{} {}",
                sol_type_entity(entity, &p.ty, true, ctx),
                p_name
            ));
        }
    }
    parts.join(", ")
}

fn route_has_mapping_param(route: &Route) -> bool {
    route.params.iter().any(|p| is_mapping_type(&p.ty))
}

/// `call name(...)` is an in-contract invocation that keeps the caller's
/// `msg.sender`, so it lowers to a direct (internal) Solidity call. Private
/// routes are `internal`; a non-private `call` target must be `public`
/// because `external` functions cannot be called internally.
fn route_function_visibility(route: &Route, entity: &Entity) -> (&'static str, &'static str) {
    if route.is_private {
        ("internal", "_")
    } else if route_has_mapping_param(route) {
        // Solidity rejects mapping parameters on external/public entry
        // points — only `internal` may take `storage` mapping refs.
        ("internal", "")
    } else if entity_calls_route(entity, &route.name) {
        ("public", "")
    } else {
        ("external", "")
    }
}

fn push_entity_member_bindings(entity: &Entity, ctx: &EvmCtx, scratch: &RefCell<EmitScratch>) {
    let mut types = StdHashMap::new();
    for m in &entity.members {
        let pty = sol_type_entity(entity, &m.ty, true, ctx);
        types.insert(m.name.clone(), pty);
    }
    scratch.borrow_mut().set_entity_member_types(types);
}

fn push_route_param_bindings(route: &Route, entity: &Entity, ctx: &EvmCtx, scratch: &RefCell<EmitScratch>) {
    for p in &route.params {
        if is_mapping_type(&p.ty) {
            let pty = format!(
                "{} storage",
                sol_type_entity(entity, &p.ty, false, ctx)
            );
            scratch.borrow_mut().push_let_binding(&p.name, &pty);
            if let crate::ast::Type::Generic(_, tps) = &p.ty {
                if let Some(k_ty) = tps.first() {
                    let k_sol = sol_type(k_ty, false);
                    let exists_ty = format!("mapping({} => bool) storage", k_sol);
                    scratch
                        .borrow_mut()
                        .push_let_binding(&format!("{}_exists", p.name), &exists_ty);
                    scratch
                        .borrow_mut()
                        .push_let_binding(&format!("{}_keys", p.name), &format!("{}[] storage", k_sol));
                }
            }
        } else {
            let pty = sol_type_entity(entity, &p.ty, true, ctx);
            scratch.borrow_mut().push_let_binding(&p.name, &pty);
        }
    }
}

fn pop_route_param_bindings(route: &Route, scratch: &RefCell<EmitScratch>) {
    for p in &route.params {
        if is_mapping_type(&p.ty) {
            scratch
                .borrow_mut()
                .pop_let_binding(&format!("{}_keys", p.name));
            scratch
                .borrow_mut()
                .pop_let_binding(&format!("{}_exists", p.name));
        }
        scratch.borrow_mut().pop_let_binding(&p.name);
    }
}

// ---------------------------------------------------------------------------
// Send option extraction
// ---------------------------------------------------------------------------

// ---------------------------------------------------------------------------
// Route action lowering
// ---------------------------------------------------------------------------

// ---------------------------------------------------------------------------
// Cross-contract call helper (EVM-specific: typed-address method call with return value)
// ---------------------------------------------------------------------------

/// If `base.method(args)` where `base: Address<SomeEntity>`, emit `ISomeEntity(base).method(args)`
/// and infer the return type from the target entity's route definition.
/// Returns `Some((sol_return_type, sol_expression))` or `None` if not a typed-addr call.
// ---------------------------------------------------------------------------
// Member update generation
// ---------------------------------------------------------------------------

// ---------------------------------------------------------------------------
// Route implementation
// ---------------------------------------------------------------------------

/// True if the route should be emitted as a regular Solidity function.
///
/// A route named `constructor` is treated as an init route on EVM even if it
/// was not declared with the explicit `init` keyword: Solidity reserves
/// `constructor` and emitting `function constructor(...)` would produce
/// invalid syntax. The body of such a route is folded into the synthesized
/// Solidity constructor (or `initialize()` in deterministic mode) by
/// `find_init_route` / `gen_constructor_impl`.
pub(super) fn is_emittable_route(route: &Route) -> bool {
    !route.is_init && route.name != "constructor" && route.recover_tag.is_none()
}

/// Whether the emitted Solidity function is `view` or `pure`, so a `view`
/// caller (an invariant check) may call it.
pub(crate) fn route_is_evm_read_only(route: &Route, entity: &Entity) -> bool {
    route_has_mapping_param(route) || route.is_pure || route.is_view || route_infer_evm_view(entity, route)
}

fn push_route_mutability_modifiers(modifiers: &mut Vec<&str>, route: &Route, entity: &Entity) {
    if route_has_mapping_param(route) {
        modifiers.push("view");
    } else if route.is_pure {
        modifiers.push("pure");
    } else if route.is_view || route_infer_evm_view(entity, route) {
        modifiers.push("view");
    }
    if route_function_visibility(route, entity).0 != "internal"
        && route_accepts_native_value(route, entity)
    {
        modifiers.push("payable");
    }
}

fn gen_receive_or_fallback(
    entity: &Entity,
    route: &Route,
    program: &Program,
    typed: &TypedProgram,
    ctx: &EvmCtx,
    scratch: &RefCell<EmitScratch>,
) -> String {
    let payable = route_accepts_native_value(route, entity);
    let modifiers = if payable { " payable" } else { "" };

    let mut out = format!("    {}() external{} {{\n", route.name, modifiers,);
    out.push_str(&required_checked_body(entity, route, program, typed, ctx, scratch));
    out.push_str("    }\n\n");
    out
}

/// Member defaults written at the start of an init body, so where checks,
/// transforms and effects read the same pre-state as Lean (`State.default`).
/// Transformed members are pre-written only when their declared default differs
/// from zeroed storage; the transform commit overwrites them afterwards.
fn gen_init_defaults(
    entity: &Entity,
    init_route: Option<&Route>,
    typed: &TypedProgram,
    ctx: &EvmCtx,
    scratch: &RefCell<EmitScratch>,
) -> String {
    let mut out = String::new();
    for member in &entity.members {
        if member.is_identity || is_mapping_type(&member.ty) {
            continue;
        }
        let has_transform = init_route
            .map(|r| member.transforms.iter().any(|t| t.route_name == r.name))
            .unwrap_or(false);
        let declared = typed.default(&entity.name, &member.name);
        let in_pieces = is_stored_in_pieces(entity, &member.ty, ctx);
        let (lines, value) = match declared {
            Some(d) if !d.zero => crate::codegen::solidity::core::checked::print_closed_expr(
                &d.value,
                &d.bindings,
                &typed.total_fns,
                Some(entity),
                ctx,
                scratch,
            ),
            None if member.default_value.is_some() => {
                panic!("default of `{}.{}` is not checked", entity.name, member.name)
            }
            _ if has_transform => continue,
            _ if in_pieces => {
                out.push_str(&format!("        delete {};\n", member.name));
                continue;
            }
            _ => (Vec::new(), default_value_entity(entity, &member.ty, ctx)),
        };
        if value.is_empty() {
            continue;
        }
        if in_pieces {
            let (m, next) = (&member.name, format!("next_{}", member.name));
            out.push_str("        {\n");
            for line in lines {
                out.push_str(&format!("            {line}\n"));
            }
            out.push_str(&format!("            {} {next} = {value};\n", sol_type_entity(entity, &member.ty, true, ctx)));
            let store = store_in_pieces(m, &next, entity, &member.ty, ctx, &format!("_cam_i_{m}"));
            out.push_str(&format!("            {store}\n        }}\n"));
        } else if lines.is_empty() {
            out.push_str(&format!("        {} = {};\n", member.name, value));
        } else {
            out.push_str("        {\n");
            for line in lines {
                out.push_str(&format!("            {line}\n"));
            }
            out.push_str(&format!("            {} = {};\n", member.name, value));
            out.push_str("        }\n");
        }
    }
    out
}

/// The body of an init route (unphased, phased or mixed), printed from its
/// checked IR like any other route.
fn gen_init_body(
    entity: &Entity,
    route: &Route,
    program: &Program,
    typed: &TypedProgram,
    ctx: &EvmCtx,
    scratch: &RefCell<EmitScratch>,
) -> String {
    required_checked_body(entity, route, program, typed, ctx, scratch)
}

// ---------------------------------------------------------------------------
// Deterministic addresses: helpers
// ---------------------------------------------------------------------------

/// Find the "init" route: either one marked `is_init`, or the one named "constructor".
pub(super) fn find_init_route(entity: &Entity) -> Option<&Route> {
    entity
        .routes
        .iter()
        .find(|r| r.is_init)
        .or_else(|| entity.routes.iter().find(|r| r.name == "constructor"))
}

/// Whether the entity's init route has parameters beyond identity members.
pub(crate) fn has_non_identity_init_params(entity: &Entity) -> bool {
    find_init_route(entity)
        .map(|r| !r.params.is_empty())
        .unwrap_or(false)
}

/// The deployment's value under the factory: `create2` sends it to the
/// (payable) constructor, and `initialize()` is a separate call without value,
/// so the constructor keeps it for the init route's `msg::value`.
pub(crate) const CONSTRUCTOR_VALUE: &str = "__cam_constructorValue";

thread_local! {
    /// While the init route (its defaults, transforms and body) is printed
    /// where `msg.value` is not the deployment's value: what to print instead.
    static INIT_VALUE: std::cell::RefCell<Option<String>> = const { std::cell::RefCell::new(None) };
}

/// The spelling of `msg::value` in the init code being printed, if not `msg.value`.
pub(crate) fn init_value_override() -> Option<String> {
    INIT_VALUE.with(|v| v.borrow().clone())
}

fn with_init_value<T>(value: Option<String>, f: impl FnOnce() -> T) -> T {
    let saved = INIT_VALUE.with(|v| std::mem::replace(&mut *v.borrow_mut(), value));
    let out = f();
    INIT_VALUE.with(|v| *v.borrow_mut() = saved);
    out
}

/// The init route, its member transforms or a member default reads `msg::value`.
pub(crate) fn init_reads_value(entity: &Entity) -> bool {
    let reads = |text: String| text.contains("MsgField(\"value\")");
    let route = find_init_route(entity);
    route.is_some_and(|r| reads(format!("{r:?}")))
        || entity.members.iter().any(|m| {
            m.default_value.as_ref().is_some_and(|d| reads(format!("{d:?}")))
                || route.is_some_and(|r| m.transforms.iter().any(|t| t.route_name == r.name && reads(format!("{:?}", t.body))))
        })
}

/// Constructor for deterministic mode: `constructor(address factory_, identity_params...) { ... }`
/// Only sets _factory and identity immutables. Non-identity init-route logic goes to initialize().
pub(super) fn gen_constructor_deterministic(
    entity: &Entity,
    program: &Program,
    typed: &TypedProgram,
    ctx: &EvmCtx,
    scratch: &RefCell<EmitScratch>,
) -> String {
    let init_route = find_init_route(entity);

    let identity_params: Vec<String> = entity
        .members
        .iter()
        .filter(|m| m.is_identity)
        .map(|m| format!("{} {}_", sol_type_entity(entity, &m.ty, true, ctx), m.name))
        .collect();

    let mut all_params = vec!["address factory_".to_string()];
    all_params.extend(identity_params);

    // Phase EVM-15 H4 (Cluster C): by default emit `payable` so deploy
    // sites can pass `value:`. Projects may opt out via
    // `evm.allow_constructor_payable: false` (CH WP-C).
    let payable = if ctx.allow_constructor_payable { " payable" } else { "" };
    let mut out = format!(
        "    constructor({}){} {{\n",
        all_params.join(", "),
        payable
    );
    out.push_str("        require(factory_ != address(0), \"zero factory\");\n");
    out.push_str("        _factory = factory_;\n");

    for member in entity.members.iter().filter(|m| m.is_identity) {
        out.push_str(&format!("        {} = {}_;\n", member.name, member.name));
    }
    let reads_value = init_reads_value(entity);
    if reads_value && ctx.allow_constructor_payable && has_non_identity_init_params(entity) {
        out.push_str(&format!("        {CONSTRUCTOR_VALUE} = msg.value;\n"));
    }

    // If there's no init route or init route has no params, initialize non-identity
    // members with defaults directly in the constructor (no initialize() needed).
    // A non-payable constructor has no value (and solc refuses to read it).
    if init_route.is_none() || !has_non_identity_init_params(entity) {
        let value = (!ctx.allow_constructor_payable).then(|| "uint256(0)".to_owned());
        with_init_value(value, || {
            out.push_str(&gen_init_defaults(entity, init_route, typed, ctx, scratch));
            if let Some(route) = init_route {
                out.push_str(&gen_init_body(entity, route, program, typed, ctx, scratch));
            }
        });
    }

    out.push_str("    }\n");
    out
}

/// Generate initialize() for deterministic mode. Emitted when the init route has
/// non-identity params, and always for an upgradeable entity, where it is the
/// bootstrap (`initialize` / `__cam_bootstrap`, see `upgrade.rs`).
pub(super) fn gen_initialize_fn(
    entity: &Entity,
    program: &Program,
    typed: &TypedProgram,
    ctx: &EvmCtx,
    scratch: &RefCell<EmitScratch>,
) -> String {
    let init_route = find_init_route(entity);
    if init_route.is_none() && ctx.upgrade_policy(&entity.name).is_none() {
        return String::new();
    }

    let init_route_params = init_route.map(|r| r.params.as_slice()).unwrap_or_default();
    let init_params: Vec<String> = init_route_params
        .iter()
        .zip(route_param_spellings(entity, init_route_params))
        .map(|(p, name)| format!("{} {}", sol_type_entity(entity, &p.ty, true, ctx), name))
        .collect();

    let name = ctx.upgrade_policy(&entity.name).map_or("initialize", |p| p.bootstrap_name());
    let mut out = format!(
        "    function {}({}) external {{\n",
        name,
        init_params.join(", ")
    );
    out.push_str("        require(msg.sender == _factory, \"only factory\");\n");
    out.push_str(&format!(
        "        require(!_initialized, \"{}\");\n",
        crate::platform_throw::throw_revert_message(crate::platform_throw::ALREADY_INITIALIZED),
    ));
    out.push_str("        _initialized = true;\n");

    // Register init-route + identity-member parameter types, exactly as
    // `gen_constructor_impl` does. Without this the deterministic-address
    // build infers every parameter as `uint256`, so a `String` argument
    // assigned to a `String` member is coerced through `_cam_itoa` and the
    // output does not compile — a divergence between the two builds of the
    // same source.
    for member in entity.members.iter().filter(|m| m.is_identity) {
        let pty = sol_type_entity(entity, &member.ty, true, ctx);
        scratch
            .borrow_mut()
            .push_let_binding(&format!("{}_", member.name), &pty);
    }
    let params = init_route.map(|r| r.params.as_slice()).unwrap_or_default();
    for p in params {
        let pty = sol_type_entity(entity, &p.ty, true, ctx);
        scratch.borrow_mut().push_let_binding(&p.name, &pty);
    }

    // `initialize()` carries no value: the deployment's is the constructor's.
    let value = ctx.upgrade_policy(&entity.name).is_none().then(|| {
        if ctx.allow_constructor_payable { CONSTRUCTOR_VALUE.to_owned() } else { "uint256(0)".to_owned() }
    });
    with_init_value(value, || {
        out.push_str(&gen_init_defaults(entity, init_route, typed, ctx, scratch));
        if let Some(route) = init_route {
            out.push_str(&gen_init_body(entity, route, program, typed, ctx, scratch));
        }
    });

    for p in params {
        scratch.borrow_mut().pop_let_binding(&p.name);
    }
    for member in entity.members.iter().filter(|m| m.is_identity) {
        scratch
            .borrow_mut()
            .pop_let_binding(&format!("{}_", member.name));
    }

    out.push_str("    }\n");
    out
}

/// The member and route layout the checked route printer needs for `entity`.
pub(crate) fn route_layout<'a>(entity: &'a Entity, program: &'a Program, ctx: &EvmCtx) -> RouteLayout<'a> {
RouteLayout {
    program,
    entity,
    members: entity.members.iter().map(|m| m.name.clone()).collect(),
    identity: entity
        .members
        .iter()
        .filter(|m| m.is_identity)
        .map(|m| m.name.clone())
        .collect(),
    maps: entity
        .members
        .iter()
        .filter(|m| is_mapping_type(&m.ty))
        .map(|m| {
            let layout = MapLayout {
                exists: ctx.member_has_exists_sidecar(&entity.name, &m.name),
                iterated: ctx.hashmap_member_is_iterated(entity, &m.name),
                inner_exists: ctx.member_has_inner_exists(entity, &m.name),
            };
            (m.name.clone(), layout)
        })
        .collect(),
    private: entity
        .routes
        .iter()
        .filter(|r| r.is_private)
        .map(|r| r.name.clone())
        .collect(),
}
}

/// The body of `route` printed from its checked IR, when the checked printer owns it.
fn checked_route_body(
    entity: &Entity,
    route: &Route,
    program: &Program,
    typed: &TypedProgram,
    ctx: &EvmCtx,
    scratch: &RefCell<EmitScratch>,
) -> Option<String> {
    let layout = route_layout(entity, program, ctx);
    let checked = typed
        .route(&entity.name, &route.name)
        .filter(|r| checked_route_printable(r, &layout, typed, ctx).is_ok())?;
    if !crate::ast::is_init_route(route) {
        return Some(gen_checked_route_body(checked, layout, &typed.total_fns, ctx, scratch));
    }
    // An init route's `from` is its deployment authority: the factory checks
    // the deployer before `initialize` runs, where `msg.sender` is the factory.
    let mut init = checked.clone();
    let deployer_guard = |g: &crate::ir::checked::Guard| matches!(g, crate::ir::checked::Guard::From { .. });
    init.guards.retain(|g| !deployer_guard(g));
    for phase in &mut init.phases {
        phase.guards.retain(|g| !deployer_guard(g));
    }
    Some(gen_checked_route_body(&init, layout, &typed.total_fns, ctx, scratch))
}

/// The body of `route` from the checked printer; validation refuses (X01)
/// every route it cannot lower (C47), so a miss here is a compiler bug.
fn required_checked_body(
    entity: &Entity,
    route: &Route,
    program: &Program,
    typed: &TypedProgram,
    ctx: &EvmCtx,
    scratch: &RefCell<EmitScratch>,
) -> String {
    checked_route_body(entity, route, program, typed, ctx, scratch).unwrap_or_else(|| {
        panic!(
            "EVM codegen: `{}::{}` has no checked lowering; validation should have refused it (X01)",
            entity.name, route.name
        )
    })
}

/// Routes the checked IR selects but the Solidity printer cannot lower, with
/// the printer's reason. Validation reports them as X01 (C47): codegen has no
/// other route printer to fall back to.
pub(crate) fn solidity_route_declines(
    program: &Program,
    typed: &TypedProgram,
) -> Vec<(String, String, &'static str)> {
    let ctx = EvmCtx::build(program, true, true);
    let mut out = Vec::new();
    for r in &typed.routes {
        let Some(entity) = program.entities.iter().find(|e| e.name == r.entity) else {
            continue;
        };
        let layout = route_layout(entity, program, &ctx);
        if let Err(why) = checked_route_printable(r, &layout, typed, &ctx) {
            out.push((r.entity.clone(), r.name.clone(), why));
        }
    }
    out
}

/// A route's Solidity function, its body printed from the checked IR.
pub(super) fn gen_route_impl_ext(
    entity: &Entity,
    route: &Route,
    program: &Program,
    typed: &TypedProgram,
    ctx: &EvmCtx,
    scratch: &RefCell<EmitScratch>,
) -> String {
    if !is_emittable_route(route) {
        return String::new();
    }

    if route.name == "receive" || route.name == "fallback" {
        return gen_receive_or_fallback(entity, route, program, typed, ctx, scratch);
    }

    let ret = match &route.return_type {
        Some(ty) => format!(" returns ({})", sol_return_type(entity, ty, ctx)),
        None => String::new(),
    };

    let mut modifiers: Vec<&str> = Vec::new();
    push_route_mutability_modifiers(&mut modifiers, route, entity);
    let modifiers_str = if modifiers.is_empty() {
        String::new()
    } else {
        format!(" {}", modifiers.join(" "))
    };

    let (visibility, fn_name_prefix) = route_function_visibility(route, entity);

    scratch.borrow_mut().clear_route_unreachable();
    let mut out = format!(
        "    function {}{}({}) {}{}{} {{\n",
        fn_name_prefix,
        sol_sanitize_ident(&route.name),
        gen_params_entity(entity, &route.params, ctx),
        visibility,
        modifiers_str,
        ret
    );

    push_route_param_bindings(route, entity, ctx, scratch);
    push_entity_member_bindings(entity, ctx, scratch);

    // An upgrade runs only through the proxy: checked before any guard reads
    // (proxy) storage.
    if ctx.upgrade_policy(&entity.name).is_some() && super::upgrade::route_upgrades(route) {
        out.push_str("        _cam_requireProxy();\n");
    }
    out.push_str(&required_checked_body(entity, route, program, typed, ctx, scratch));

    pop_route_param_bindings(route, scratch);
    scratch.borrow_mut().clear_entity_member_types();

    out.push_str("    }\n");
    out
}

/// External self-call wrapper for a private route (P0-A / EVA-09).
pub(super) fn cam_self_wrapper_name(route_name: &str) -> String {
    format!("_camSelf_{}", sol_sanitize_ident(route_name))
}


/// Transient slot of the self-call flag: `keccak256("cambrian.camSelf.flag")`.
/// Inline assembly only accepts literal slots, hence the spelled-out hash.
const CAM_SELF_FLAG_SLOT: &str =
    "0x2f95d6954779d35ee175fe516673654593c6b7293b0950df1ebfd841620a1198";

/// Private routes reached by a same-entity send go through `this._camSelf_*`
/// so the callee sees `msg.sender == address(this)`. The wrapper also demands
/// the transient flag that only `_camSelfCall_*` sets around that call, and
/// clears it before the body runs: calldata forwarded to `this` by any route
/// (or by the private body itself) cannot reach the wrapper (EVA-09 / R6).
pub(super) fn gen_cam_self_wrappers(
    entity: &Entity,
    program: &Program,
    ctx: &EvmCtx,
) -> String {
    let targets = collect_private_self_send_routes(entity, program);
    let mut out = String::new();
    for route_name in targets {
        let route = entity
            .routes
            .iter()
            .find(|r| r.name == route_name)
            .expect("private self-send target route");
        let wrapper = cam_self_wrapper_name(&route.name);
        let caller = cam_self_caller_name(&route.name);
        let (_, prefix) = route_function_visibility(route, entity);
        let internal = format!("{}{}", prefix, sol_sanitize_ident(&route.name));
        let params = gen_params_entity(entity, &route.params, ctx);
        let args = route_param_spellings(entity, &route.params).join(", ");
        let caller_params = if params.is_empty() {
            "uint256 _camValue".to_string()
        } else {
            format!("uint256 _camValue, {}", params)
        };
        let slot = CAM_SELF_FLAG_SLOT;
        out.push_str(&format!(
            "    function {caller}({caller_params}) private {{\n        uint256 _camPrev;\n        assembly (\"memory-safe\") {{\n            _camPrev := tload({slot})\n            tstore({slot}, 1)\n        }}\n        this.{wrapper}{{value: _camValue}}({args});\n        assembly (\"memory-safe\") {{\n            tstore({slot}, _camPrev)\n        }}\n    }}\n\n",
        ));
        // The wrapper is `payable` so an `accept` route can take value; any
        // other private route rejects it as Solidity's payable check would.
        let value_check = if route_accepts_native_value(route, entity) {
            String::new()
        } else {
            "        if (msg.value != 0) revert();\n".to_owned()
        };
        out.push_str(&format!(
            "    function {wrapper}({params}) external payable {{\n{value_check}        uint256 _camFlag;\n        assembly (\"memory-safe\") {{\n            _camFlag := tload({slot})\n        }}\n        require(msg.sender == address(this) && _camFlag == 1, \"cam:self-only\");\n        assembly (\"memory-safe\") {{\n            tstore({slot}, 0)\n        }}\n        {internal}({args});\n    }}\n\n",
        ));
    }
    out
}
