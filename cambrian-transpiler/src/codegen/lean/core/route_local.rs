// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! LeanCore route helpers over `s : State`: macro helpers, the
//! application of member transforms (`{ s with … }`) that the checked route
//! printer splices into each phase, and route parameter types.

use std::collections::{HashMap, HashSet};

use crate::ast::{
    Entity, Program, Route, };

use super::super::expr::{
    expr_needs_world, gen_expr, LeanExprCtx,
};
use super::super::LeanProfile;
use super::hashmap::hashmap_transform_fields;
use super::map_analysis::{member_is_hashmap, member_needs_keys_list};
use super::types::{lower_type, LeanTypeCtx};
use crate::codegen::ResolvedTransform;

// ---------------------------------------------------------------------------
// From-clause checks + arg helpers (state-local)
// ---------------------------------------------------------------------------

pub(crate) fn route_args_with_space(args: &str) -> String {
    if args.is_empty() {
        String::new()
    } else {
        format!(" {}", args)
    }
}

// ---------------------------------------------------------------------------
// Per-clause `_pre_<i>` predicate
// ---------------------------------------------------------------------------

/// State-local `macro_*` helpers for `@name(args)` (mirrors Solidity
/// `function macro_<name>`).
///
/// State-only macros (`world_dependent = false`) belong in the entity
/// file so member transforms can call them without importing Routes
/// (World import cycle). World-dependent macros stay in `*Routes.lean`
/// `Local`, which already imports `World`.
pub(crate) fn emit_macro_helpers(
    out: &mut String,
    program: &Program,
    entity: &Entity,
    profile: LeanProfile,
    world_dependent: bool,
) -> bool {
    // The default profile inlines every macro through the checked IR (P11b-6f);
    // the helpers serve the predictable profile only.
    if entity.macros.is_empty() || !profile.predictable {
        return false;
    }
    let type_ctx = LeanTypeCtx::for_entity(
        program,
        &entity.name,
        &entity.records,
        &entity.enums,
        &entity.type_aliases,
        profile,
    );
    let start = out.len();
    for mac in &entity.macros {
        let needs_world = expr_needs_world(entity, &mac.body);
        if needs_world != world_dependent {
            continue;
        }
        out.push_str(&format!("def macro_{}", mac.name));
        if needs_world {
            out.push_str(" (w : Cambrian.Generated.World)");
        }
        out.push_str(&format!(
            " (s : {}.State) (ctx : Cambrian.MsgCtx) (inst : {}.Identity)",
            entity.name, entity.name,
        ));
        let mut params = HashSet::new();
        let mut hashmap_idents = HashSet::new();
        for p in &mac.params {
            out.push_str(&format!(
                " ({} : {})",
                super::types::lean_safe_ident(&p.name),
                lower_type(&p.ty, &type_ctx),
            ));
            params.insert(p.name.clone());
            if matches!(&p.ty, crate::ast::Type::Generic(g, _) if g == "HashMap") {
                hashmap_idents.insert(p.name.clone());
            }
        }
        out.push_str(&format!(
            " : {} :=\n  ",
            lower_type(&mac.return_type, &type_ctx),
        ));
        let expr_ctx = LeanExprCtx {
            type_ctx: LeanTypeCtx::for_entity(
                program,
                &entity.name,
                &entity.records,
                &entity.enums,
                &entity.type_aliases,
                profile,
            ),
            entity,
            local_enums: &entity.enums,
            pure_fns: &program.pure_fns,
            lets: HashSet::new(),
            route_params: params,
            route_name: None,
            phase_name: None,
            route_arg_names: vec![],
            in_transform: false,
            state_var: "s".to_string(),
            derived_helpers: HashSet::new(),
            world_var: if needs_world {
                Some("w".to_string())
            } else {
                None
            },
            instance_var: Some("inst".to_string()),
            qualified_instances: HashMap::new(),
            deploy_bindings: HashMap::new(),
            hashmap_idents,
            nat_idents: HashSet::new(),
            trace_acc_var: None,
            expected_bitvec_width: super::super::expr::bitvec_width_of_type(
                &mac.return_type,
                &type_ctx,
            ),
            expected_signed: Some(super::types::type_is_signed(
                &mac.return_type,
                &type_ctx,
            )),
            expected_collection: super::super::expr::collection_shape_of_type(
                &mac.return_type,
                &type_ctx,
            ),
            msg_sender_override: None,
            pure_fn: None,
        };
        out.push_str(&gen_expr(&mac.body, &expr_ctx));
        out.push_str("\n\n");
    }
    out.len() > start
}

// ---------------------------------------------------------------------------
// Body assembly
// ---------------------------------------------------------------------------

/// Compose a single Lean expression that produces the post-route state
/// by applying every transform on top of the inbound `s`. Returns
/// `s` literally when there are no transforms.
///
/// When any transform body uses checked `+`/`-`/`*` under
/// `lean.numerics: overflow-panic`, the term has type
/// `RouteResult State` (bind with `←`); otherwise it is a total `State`.
pub(crate) fn apply_transforms_term(
    program: &Program,
    entity: &Entity,
    route: &Route,
    transforms: &[ResolvedTransform<'_>],
    profile: LeanProfile,
) -> String {
    if transforms.is_empty() {
        return "s".to_string();
    }
    let route_args = route_arg_list(route);
    let route_args_sp = route_args_with_space(&route_args);
    let any_checked = transforms_use_checked_arith(transforms, profile, program);

    if !any_checked {
        let mut parts: Vec<String> = Vec::new();
        for rt in transforms {
            let captured = super::super::member::phase_captured_vars_before(
                program,
                entity,
                route,
                rt.phase.as_deref(),
                profile,
            );
            let captured_sp = if captured.is_empty() {
                String::new()
            } else {
                let names: Vec<String> = captured
                    .iter()
                    .map(|(n, _)| super::types::lean_safe_ident(n))
                    .collect();
                format!(" {}", names.join(" "))
            };
            if member_is_hashmap(rt.member) && member_needs_keys_list(entity, &rt.member.name) {
                let ctx = expr_ctx_for(
                    program,
                    entity,
                    route,
                    rt.phase.as_deref(),
                    false,
                    profile,
                );
                let mut fields = hashmap_transform_fields(
                    entity,
                    rt.member,
                    &route.name,
                    rt.phase.as_deref(),
                    &format!("{}{}", route_args_sp, captured_sp),
                    &rt.transform.body,
                    &ctx,
                );
                // P11b-6f: the key list from the checked IR on the default profile.
                if !profile.predictable {
                    let keys = super::super::member::checked_keys_field(
                        program,
                        entity,
                        rt.member,
                        route,
                        rt.phase.as_deref(),
                        profile,
                    )
                    .unwrap_or_else(|e| panic!("key list of `{}.{}`: {e}", entity.name, rt.member.name));
                    fields.truncate(1);
                    fields.extend(keys);
                }
                parts.extend(fields);
            } else {
                parts.push(format!(
                    "{} := {}.Members.M_{}.{}{} s ctx{} inst{}{}",
                    rt.member.name,
                    entity.name,
                    rt.member.name,
                    route.name,
                    match rt.phase.as_deref() {
                        Some(p) => format!("_{}", p),
                        None => String::new(),
                    },
                    if profile.predictable { "" } else { " w.block" },
                    route_args_sp,
                    captured_sp,
                ));
            }
        }
        return format!("{{ s with {} }}", parts.join(", "));
    }

    // Monadic path: bind RouteResult transforms, then `pure` the record update.
    let mut lines: Vec<String> = Vec::new();
    let mut with_parts: Vec<String> = Vec::new();
    for rt in transforms {
        let captured = super::super::member::phase_captured_vars_before(
            program,
            entity,
            route,
            rt.phase.as_deref(),
            profile,
        );
        let captured_sp = if captured.is_empty() {
            String::new()
        } else {
            let names: Vec<String> = captured
                .iter()
                .map(|(n, _)| super::types::lean_safe_ident(n))
                .collect();
            format!(" {}", names.join(" "))
        };
        let call = format!(
            "{}.Members.M_{}.{}{} s ctx{} inst{}{}",
            entity.name,
            rt.member.name,
            route.name,
            match rt.phase.as_deref() {
                Some(p) => format!("_{}", p),
                None => String::new(),
            },
            if profile.predictable { "" } else { " w.block" },
            route_args_sp,
            captured_sp,
        );
        let binder = format!("__{}", rt.member.name);
        if super::super::member::transform_def_fails(program, rt.transform, profile) {
            lines.push(format!("  let {binder} ← {call}"));
        } else {
            lines.push(format!("  let {binder} := {call}"));
        }
        with_parts.push(format!("{} := {binder}", rt.member.name));
        // P11b-6f: a map that keeps a key list updates it here too, from the
        // checked IR (the legacy monadic path never did; predictable is frozen).
        if !profile.predictable
            && member_is_hashmap(rt.member)
            && member_needs_keys_list(entity, &rt.member.name)
        {
            let keys = super::super::member::checked_keys_field(
                program,
                entity,
                rt.member,
                route,
                rt.phase.as_deref(),
                profile,
            )
            .unwrap_or_else(|e| panic!("key list of `{}.{}`: {e}", entity.name, rt.member.name));
            with_parts.extend(keys);
        }
    }
    lines.push(format!("  pure {{ s with {} }}", with_parts.join(", ")));
    format!("(do\n{})", lines.join("\n"))
}

pub(crate) fn transforms_use_checked_arith(
    transforms: &[ResolvedTransform<'_>],
    profile: LeanProfile,
    program: &Program,
) -> bool {
    transforms
        .iter()
        .any(|rt| super::super::member::transform_def_fails(program, rt.transform, profile))
}

// ---------------------------------------------------------------------------
// Throw-code helpers
// ---------------------------------------------------------------------------

// ---------------------------------------------------------------------------
// Param / expr-ctx / indent helpers
// ---------------------------------------------------------------------------

pub(crate) fn lower_route_param_type(
    program: &Program,
    entity: &Entity,
    ty: &crate::ast::Type,
    profile: LeanProfile,
) -> String {
    let ctx = LeanTypeCtx::for_entity(
        program,
        &entity.name,
        &entity.records,
        &entity.enums,
        &entity.type_aliases,
        profile,
    );
    lower_type(ty, &ctx)
}

pub(crate) fn route_arg_list(route: &Route) -> String {
    route
        .params
        .iter()
        .map(|p| super::types::lean_safe_ident(&p.name))
        .collect::<Vec<String>>()
        .join(" ")
}

/// The [`LeanExprCtx`] of a member transform body over the state `s`.
pub(crate) fn expr_ctx_for<'a>(
    program: &'a Program,
    entity: &'a Entity,
    route: &'a Route,
    phase: Option<&'a str>,
    in_transform: bool,
    profile: LeanProfile,
) -> LeanExprCtx<'a> {
    let mut params = HashSet::new();
    for p in &route.params {
        params.insert(p.name.clone());
    }
    let type_ctx = LeanTypeCtx::for_entity(
        program,
        &entity.name,
        &entity.records,
        &entity.enums,
        &entity.type_aliases,
        profile,
    );
    let expected_bitvec_width = route
        .return_type
        .as_ref()
        .and_then(|ty| super::super::expr::bitvec_width_of_type(ty, &type_ctx));
    let expected_signed = route
        .return_type
        .as_ref()
        .map(|ty| super::types::type_is_signed(ty, &type_ctx));
    LeanExprCtx {
        type_ctx,
        entity,
        local_enums: &entity.enums,
        pure_fns: &program.pure_fns,
        lets: HashSet::new(),
        route_params: params,
        route_name: Some(route.name.clone()),
        phase_name: phase.map(|s| s.to_string()),
        route_arg_names: route.params.iter().map(|p| p.name.clone()).collect(),
        in_transform,
        state_var: "s".to_string(),
        derived_helpers: HashSet::new(),
        world_var: None,
        instance_var: Some("inst".to_string()),
        qualified_instances: HashMap::new(),
        deploy_bindings: HashMap::new(),
        hashmap_idents: std::collections::HashSet::new(),
        nat_idents: std::collections::HashSet::new(),
        trace_acc_var: None,
        expected_bitvec_width,
        expected_signed,
        expected_collection: None,
        msg_sender_override: None,
        pure_fn: None,
    }
}

// ---------------------------------------------------------------------------
// Phase State helpers
// ---------------------------------------------------------------------------

