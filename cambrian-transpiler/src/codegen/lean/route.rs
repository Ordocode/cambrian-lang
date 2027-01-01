// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! Lean-EVM adapter — route assemblers.
//!
//! Orchestrates `<Entity>.Routes.*` emission: each route's `def` comes from
//! the checked printer ([`super::checked`]); this module adds the signature,
//! the same-entity `mutual` SCC policy, and the proof lemmas that mention
//! `World`. Macro helpers and transform application live in
//! [`super::core::route_local`].
//!
//! Return-type policy: a route that cannot fail ([`route_fail_mode`])
//! returns `World` (or `World × T` for a view route); any failure surface
//! wraps the result in `Cambrian.RouteResult`.

use std::collections::HashSet;

use crate::ast::{Entity, Program, Route};
use crate::codegen::{collect_transforms, order_transforms_temporally};

use super::core::route_local::{apply_transforms_term, emit_macro_helpers, lower_route_param_type};
use super::core::types::{lean_decl_ident, lower_type, LeanTypeCtx};
use super::evm::world::entity_field_name;
use super::LeanProfile;

/// One Routes-namespace definition, ready to render under either
/// [`RouteRenderMode`].
#[derive(Clone, Debug)]
pub struct RouteItem {
    pub entity: String,
    pub name: String,
    /// Everything after `def <name>` (binders, return type, `:=`, body).
    pub after_name: String,
    pub attrs: String,
    pub lemmas: String,
}

/// How to assemble [`RouteItem`]s into Lean source.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RouteRenderMode {
    /// `namespace <E>.Routes` with short names; recursive SCCs wrap in
    /// `mutual` / `partial def`; attributes and lemmas kept.
    Standalone,
    /// FQN `partial def <E>.Routes.<r>` only — for an outer cross-entity
    /// `mutual` (B-15). No `namespace` / `attribute` (Lean rejects both).
    MergedMutual,
}

/// A renderable chunk of the Routes section.
enum RoutesGroup {
    /// Same-entity recursive SCC → one `mutual` of partial defs.
    Mutual(Vec<RouteItem>),
    /// Single non-recursive route def.
    Single(RouteItem),
}

pub(crate) fn gen_routes_module_with_graphs(
    program: &Program,
    entity: &Entity,
    profile: LeanProfile,
    graphs: &crate::analysis::ProgramGraphs,
) -> String {
    if entity.routes.is_empty() {
        return String::new();
    }
    let mut out = String::new();
    out.push_str(&gen_local_module(program, entity, profile));
    out.push_str(&render_routes_groups(
        &collect_routes_groups(program, entity, profile, graphs),
        entity,
        RouteRenderMode::Standalone,
    ));
    out
}

/// Named `<E>.Local.*` transitions + `_pre_*` predicates (state-only).
/// Safe to emit outside any `mutual` block — Local defs do not participate
/// in cross-entity recursion.
pub fn gen_local_module(program: &Program, entity: &Entity, profile: LeanProfile) -> String {
    let mut local = String::new();
    emit_macro_helpers(&mut local, program, entity, profile, true);
    if local.is_empty() {
        return String::new();
    }
    let mut out = String::new();
    out.push_str(&format!("namespace {}.Local\n\n", entity.name));
    out.push_str(&local);
    out.push_str(&format!("end {}.Local\n\n", entity.name));
    out
}

/// Collect Routes defs as structured groups (no string post-processing).
fn collect_routes_groups(
    program: &Program,
    entity: &Entity,
    profile: LeanProfile,
    graphs: &crate::analysis::ProgramGraphs,
) -> Vec<RoutesGroup> {
    let mut groups = Vec::new();
    for scc in order_route_sccs(graphs, entity) {
        if scc_is_recursive(graphs, entity, &scc) {
            let items: Vec<RouteItem> = scc
                .iter()
                .map(|route| {
                    make_route_item(program, entity, route, profile, /*attrs*/ false)
                })
                .collect();
            groups.push(RoutesGroup::Mutual(items));
        } else {
            let route = scc[0];
            groups.push(RoutesGroup::Single(make_route_item(program, entity, route, profile, /*attrs*/ true)));
        }
    }
    groups
}

fn make_route_item(
    program: &Program,
    entity: &Entity,
    route: &Route,
    profile: LeanProfile,
    with_attrs: bool,
) -> RouteItem {
    let after_name = split_def_after_name(&checked_route_def(program, entity, route, profile), &route.name);
    let mut attrs = String::new();
    let mut lemmas = String::new();
    if profile.proof_helpers {
        if with_attrs {
            emit_route_simp_attrs(&mut attrs, route);
        }
        emit_route_pre_lemmas(&mut lemmas, program, entity, route, profile);
    }
    RouteItem {
        entity: entity.name.clone(),
        name: lean_decl_ident(&route.name),
        after_name,
        attrs,
        lemmas,
    }
}

/// Strip the leading `def <name> ` from an entry-body chunk.
fn split_def_after_name(chunk: &str, name: &str) -> String {
    let prefix = format!("def {} ", name);
    if let Some(rest) = chunk.strip_prefix(&prefix) {
        return rest.to_string();
    }
    if let Some(idx) = chunk.find(&prefix) {
        return chunk[idx + prefix.len()..].to_string();
    }
    panic!(
        "route entry chunk for `{}` missing leading `def {} `:\n{}",
        name, name, chunk
    );
}

fn render_routes_groups(groups: &[RoutesGroup], entity: &Entity, mode: RouteRenderMode) -> String {
    match mode {
        RouteRenderMode::Standalone => {
            let mut out = String::new();
            out.push_str(&format!("namespace {}.Routes\n\n", entity.name));
            for g in groups {
                match g {
                    RoutesGroup::Mutual(items) => {
                        out.push_str("mutual\n\n");
                        for item in items {
                            out.push_str("partial def ");
                            out.push_str(&item.name);
                            out.push(' ');
                            out.push_str(&item.after_name);
                            if !item.after_name.ends_with('\n') {
                                out.push('\n');
                            }
                            out.push('\n');
                        }
                        out.push_str("end\n\n");
                        for item in items {
                            out.push_str(&item.lemmas);
                        }
                    }
                    RoutesGroup::Single(item) => {
                        out.push_str("def ");
                        out.push_str(&item.name);
                        out.push(' ');
                        out.push_str(&item.after_name);
                        if !item.after_name.ends_with('\n') {
                            out.push('\n');
                        }
                        out.push('\n');
                        out.push_str(&item.attrs);
                        out.push_str(&item.lemmas);
                    }
                }
            }
            out.push_str(&format!("end {}.Routes\n\n", entity.name));
            out
        }
        RouteRenderMode::MergedMutual => {
            // Flatten every route to FQN `partial def`; attrs/lemmas omitted
            // (Lean rejects attributes inside mutual; lemmas stay on stubs).
            let mut out = String::new();
            for g in groups {
                let items: &[RouteItem] = match g {
                    RoutesGroup::Mutual(items) => items.as_slice(),
                    RoutesGroup::Single(item) => std::slice::from_ref(item),
                };
                for item in items {
                    out.push_str("partial def ");
                    out.push_str(&item.entity);
                    out.push_str(".Routes.");
                    out.push_str(&item.name);
                    out.push(' ');
                    out.push_str(&item.after_name);
                    if !item.after_name.ends_with('\n') {
                        out.push('\n');
                    }
                    out.push('\n');
                }
            }
            out
        }
    }
}

pub(crate) fn gen_routes_wrappers_fqn_for_mutual_with_graphs(
    program: &Program,
    entity: &Entity,
    profile: LeanProfile,
    graphs: &crate::analysis::ProgramGraphs,
) -> String {
    render_routes_groups(
        &collect_routes_groups(program, entity, profile, graphs),
        entity,
        RouteRenderMode::MergedMutual,
    )
}

/// True when `scc` needs a recursive emission: either mutual recursion
/// (more than one route) or a single route that calls itself.
fn scc_is_recursive(
    graphs: &crate::analysis::ProgramGraphs,
    entity: &Entity,
    scc: &[&Route],
) -> bool {
    if scc.len() > 1 {
        return true;
    }
    let route = scc[0];
    graphs
        .callees(&entity.name, &route.name)
        .iter()
        .any(|callee| callee == &route.name)
}

/// Strongly connected components of the same-entity `call` / self-send
/// graph, ordered so that if A calls B and they are in different SCCs,
/// B's component is emitted before A's (callees first).
fn order_route_sccs<'a>(
    graphs: &crate::analysis::ProgramGraphs,
    entity: &'a Entity,
) -> Vec<Vec<&'a Route>> {
    let Some(sccs) = graphs.route_sccs.get(&entity.name) else {
        return entity.routes.iter().map(|r| vec![r]).collect();
    };
    sccs.iter()
        .map(|comp| {
            comp.iter()
                .filter_map(|n| entity.routes.iter().find(|r| r.name == *n))
                .collect()
        })
        .collect()
}

/// The route's `def`, printed over the checked IR (C45). Validation refuses
/// a route the checked IR does not select, and the checked printer lowers
/// every selected route (C47).
fn checked_route_def(program: &Program, entity: &Entity, route: &Route, profile: LeanProfile) -> String {
    let typed = super::checked::typed_program(program)
        .unwrap_or_else(|| panic!("Lean route `{}::{}`: the program was not checked", entity.name, route.name));
    let Some(checked) = typed.route(&entity.name, &route.name) else {
        let why = typed
            .unselected_routes
            .iter()
            .find(|u| u.entity == entity.name && u.name == route.name)
            .map_or("not checked", |u| u.reason);
        panic!("Lean route `{}::{}` has no checked IR ({why}); validation should have refused it", entity.name, route.name);
    };
    let body = checked_route_body(program, entity, route, checked, profile).unwrap_or_else(|why| {
        panic!("the Lean route printer cannot lower `{}::{}`: {why}", entity.name, route.name)
    });
    let return_ty = view_return_type(program, entity, route, profile);
    let fail = route_fail_mode(program, entity, route);
    let mut def = String::new();
    emit_route_signature(&mut def, program, entity, route, return_ty.as_deref(), fail, profile);
    def.push_str(" :=\n  ");
    def.push_str(&body);
    def.push_str("\n\n");
    def
}

/// Why the default-profile route printer cannot print `route`, if it cannot.
/// Validation reports it as X01 (`lean_lowering_errors`), so codegen never
/// meets one.
pub(crate) fn checked_route_lowering_error(
    program: &Program,
    entity: &Entity,
    route: &Route,
    profile: LeanProfile,
) -> Option<&'static str> {
    let typed = super::checked::typed_program(program)?;
    let checked = typed.route(&entity.name, &route.name)?;
    checked_route_body(program, entity, route, checked, profile).err()
}

fn checked_route_body(
    program: &Program,
    entity: &Entity,
    route: &Route,
    checked: &crate::ir::checked::CheckedRoute,
    profile: LeanProfile,
) -> Result<String, &'static str> {
    let failing_pures: HashSet<String> = program
        .pure_fns
        .iter()
        .filter(|f| super::expr::pure_fn_forces_fail(f, &program.pure_fns))
        .map(|f| f.name.clone())
        .collect();
    let (orders, _) = crate::validate::build_temporal_orders(entity);
    let transforms = checked
        .phases
        .iter()
        .map(|ph| {
            let t = order_transforms_temporally(
                collect_transforms(entity, &route.name, ph.name.as_deref()),
                &orders,
                &route.name,
            );
            (!t.is_empty()).then(|| {
                (
                    apply_transforms_term(program, entity, route, &t, profile),
                    super::core::route_local::transforms_use_checked_arith(&t, profile, program),
                )
            })
        })
        .collect();
    let init_guard = (profile.deterministic_addresses && crate::ast::is_init_route(route))
        .then(|| super::evm::deployment_authority::guard(program, entity, route, "inst", "ctx.sender", 0));
    let return_ty = view_return_type(program, entity, route, profile);
    let fail = route_fail_mode(program, entity, route);
    let shell = super::checked::RouteShell {
        program,
        ast_entity: entity,
        entity: &entity.name,
        field: entity_field_name(&entity.name),
        identity: entity.members.iter().filter(|m| m.is_identity).map(|m| m.name.clone()).collect(),
        fail,
        has_result: return_ty.is_some(),
        nat: profile.nat_numerics,
        overflow_panic: profile.overflow_panic,
        failing_pures: &failing_pures,
        init_guard,
        transforms,
        // As the EVM lowering: a separate `initialize()` (after the runtime
        // code is installed) only for deterministic deploys whose init route
        // takes non-identity arguments; otherwise the constructor runs it.
        inline_init: crate::ast::is_init_route(route)
            && !(profile.deterministic_addresses
                && crate::codegen::solidity::evm::route::has_non_identity_init_params(entity)),
    };
    super::checked::print_route_body(&shell, checked)
}

/// Design B — emit a per-route success characterization on top of the
/// design-A `isOk` reflection: a decidable `<route>.Pre` proposition and
/// a `<route>_isOk_iff` theorem. Only fail-mode routes get them (a route
/// that cannot fail always succeeds, so `Pre = True` adds nothing).
///
/// `Pre := (<route> …).isOk = true` is a decidable named handle that
/// `simp [cambrian_route_simp]` still expands into guards on demand;
/// `isOk_iff` is `Iff.rfl`. It is a plain named theorem (not a global
/// `@[simp]`) so it never auto-rewrites `isOk` everywhere; callers opt in.
fn emit_route_pre_lemmas(out: &mut String, program: &Program, entity: &Entity, route: &Route, profile: LeanProfile) {
    if !route_fail_mode(program, entity, route) {
        return;
    }
    let sig = pre_lemma_binders(program, entity, route, profile);
    let args = format!("{}{}", super::evm::host::host_arg(program, &entity.name, &route.name), pre_lemma_args(route));
    let name = &lean_decl_ident(&route.name);
    let is_ok_iff = lean_decl_ident(&format!("{}_isOk_iff", route.name));
    out.push_str(&format!("def {}.Pre{} : Prop :=\n", name, sig));
    out.push_str(&format!("  ({} {}).isOk = true\n\n", name, args));
    out.push_str(&format!("instance{} : Decidable ({}.Pre {}) := by\n", sig, name, args));
    out.push_str(&format!("  unfold {}.Pre; infer_instance\n\n", name));
    out.push_str(&format!("theorem {}{} :\n", is_ok_iff, sig));
    out.push_str(&format!("    ({} {}).isOk = true ↔ {}.Pre {} := Iff.rfl\n\n", name, args, name, args));
}

/// Shared binder list for the design-B `Pre` def, its `Decidable`
/// instance, and the `isOk_iff` theorem — identical to the route
/// signature's leading binders (`emit_route_signature`).
fn pre_lemma_binders(
    program: &Program,
    entity: &Entity,
    route: &Route,
    profile: LeanProfile,
) -> String {
    let mut sig = format!(
        "{} (w : Cambrian.Generated.World) (inst : {}.Identity) (ctx : Cambrian.MsgCtx)",
        host_binder(program, entity, route),
        entity.name,
    );
    for p in &route.params {
        sig.push_str(&format!(
            " ({} : {})",
            super::core::types::lean_safe_ident(&p.name),
            lower_route_param_type(program, entity, &p.ty, profile),
        ));
    }
    sig
}

/// Argument spelling for a route call inside the `Pre` artifacts:
/// `w inst ctx <param…>`.
fn pre_lemma_args(route: &Route) -> String {
    let mut s = String::from("w inst ctx");
    for p in &route.params {
        s.push(' ');
        s.push_str(&super::core::types::lean_safe_ident(&p.name));
    }
    s
}

/// ` (host : Cambrian.Generated.Host)` when the route can reach a call outside
/// the program (P9-3).
fn host_binder(program: &Program, entity: &Entity, route: &Route) -> String {
    if super::evm::host::needs_host(program, &entity.name, &route.name) {
        format!(" (host : {})", super::evm::host::HOST_TY)
    } else {
        String::new()
    }
}

/// Register the route into `cambrian_route_simp`.
fn emit_route_simp_attrs(out: &mut String, route: &Route) {
    out.push_str(&format!(
        "attribute [cambrian_route_simp] {}\n\n",
        lean_decl_ident(&route.name),
    ));
}

// ---------------------------------------------------------------------------
// Route signature emission
// ---------------------------------------------------------------------------

fn emit_route_signature(
    out: &mut String,
    program: &Program,
    entity: &Entity,
    route: &Route,
    return_ty: Option<&str>,
    fail_mode: bool,
    profile: LeanProfile,
) {
    out.push_str(&format!(
        "def {}{} (w : Cambrian.Generated.World) (inst : {}.Identity) (ctx : Cambrian.MsgCtx)",
        route.name,
        host_binder(program, entity, route),
        entity.name,
    ));
    for p in &route.params {
        out.push_str(&format!(
            " ({} : {})",
            super::core::types::lean_safe_ident(&p.name),
            lower_route_param_type(program, entity, &p.ty, profile),
        ));
    }
    let core = match return_ty {
        Some(rt) => format!("Cambrian.Generated.World × {}", rt),
        None => "Cambrian.Generated.World".to_string(),
    };
    let full = if fail_mode {
        format!("Cambrian.RouteResult ({})", core)
    } else {
        core
    };
    out.push_str(&format!(" : {}", full));
}

// ---------------------------------------------------------------------------
// Fail-mode predicates
// ---------------------------------------------------------------------------

/// [`crate::analysis::lean_route_fail_mode`] under this emission run's settings.
pub(crate) fn route_fail_mode(program: &Program, entity: &Entity, route: &Route) -> bool {
    crate::analysis::lean_route_fail_mode(
        program,
        entity,
        route,
        crate::analysis::LeanSettings {
            predictable: super::use_predictable_profile(),
            overflow_panic: super::use_overflow_panic(),
            nat: super::use_nat_numerics(),
        },
    )
}

/// True when this route is a *view*: it declares an explicit
/// `return_type` and therefore lowers to `… × T` (or `RouteResult (… ×
/// T)` if also failing). Spec emitters need this to decide whether
/// `expect return …` is meaningful (otherwise: `L6`).
pub(crate) fn route_is_view(route: &Route) -> bool {
    route.return_type.is_some()
}

/// Stable numeric `ThrowCode` for a *named* custom error (`error Foo(...)`
/// thrown via `throw Foo(args)` or `where … : throw Foo(args)`). The
/// abstract Lean model represents a revert by the identity of its error,
/// so we derive a deterministic, collision-resistant code from the error
/// name via the same FNV-1a id used for func-ids. Args are not part of
/// the revert identity and are dropped. The grammar parks `error_code: 0`
/// on named clauses, so this is the single source of truth — never emit
/// the `0` placeholder for a custom error.

// ---------------------------------------------------------------------------
// View-route return type
// ---------------------------------------------------------------------------

fn view_return_type(
    program: &Program,
    entity: &Entity,
    route: &Route,
    profile: LeanProfile,
) -> Option<String> {
    route.return_type.as_ref().map(|ty| {
        let ctx = LeanTypeCtx::for_entity(
            program,
            &entity.name,
            &entity.records,
            &entity.enums,
            &entity.type_aliases,
            profile,
        );
        lower_type(ty, &ctx)
    })
}

// ---------------------------------------------------------------------------
// Unit tests — textual SCC rewrite (PM-037)
// ---------------------------------------------------------------------------
