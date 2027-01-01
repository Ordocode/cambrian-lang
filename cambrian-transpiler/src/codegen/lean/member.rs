// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! Lean codegen — per-(member, route, phase) `def`s (P1.4 / P1.5).
//!
//! For every non-identity member with at least one declared transform,
//! we emit a sub-namespace `<Entity>.Members.M_<member>` that contains
//! one `def` per `(route, phase)` for which the transform is declared.
//! The signature mirrors the route's parameter list, but the function
//! returns the *member type* (not the full state), so route assemblers
//! can apply each transform independently — preserving Cambrian's
//! field-independent decomposition.
//!
//! See [docs/PLAN_LEAN_TARGET.md](../../docs/PLAN_LEAN_TARGET.md) §P1.4.

use std::collections::HashSet;

use crate::ast::{Entity, Member, MemberTransform, Pattern, Program, Route};
use crate::ir::place::StorageOp;

use super::core::emitter::{doc_comment, push_indent};
use super::core::types::{lean_decl_ident, lower_type, LeanTypeCtx};
use super::evm::send::{classify_dest, SendTarget};
use super::expr::{gen_expr, LeanExprCtx};
use super::LeanProfile;

/// Emit `<Entity>.Members.M_<name>` namespaces for every non-identity
/// member that has at least one transform. Returns an empty string
/// when no member needs lowering.
///
/// A transform reading `^m` of a later-declared member calls that member's
/// transform, which Lean needs defined first. Members are emitted callee
/// first, otherwise in source order, so output without such reads is
/// unchanged; consecutive definitions of one member share a namespace block.
pub fn gen_member_module(program: &Program, entity: &Entity, profile: LeanProfile) -> String {
    let mut out = String::new();
    let target_members: Vec<&Member> = entity
        .members
        .iter()
        .filter(|m| !m.is_identity && !m.transforms.is_empty())
        .collect();
    if target_members.is_empty() {
        return out;
    }
    struct Def {
        member: usize,
        name: String,
        text: String,
    }
    let mut defs: Vec<Def> = Vec::new();
    for (mi, member) in target_members.iter().enumerate() {
        for tr in &member.transforms {
            let mut text = String::new();
            emit_transform_def(&mut text, program, entity, member, tr, profile);
            let phase_suffix = tr.phase.as_deref().map(|p| format!("_{p}")).unwrap_or_default();
            let name = lean_decl_ident(&format!("{}{}", tr.route_name, phase_suffix));
            defs.push(Def { member: mi, name, text });
        }
    }
    // A call is `(<E>.Members.M_<m>.<def> s ctx …`: the trailing space keeps
    // `bump` from matching `bump_inc`.
    let calls: Vec<String> = defs
        .iter()
        .map(|d| format!("{}.Members.M_{}.{} ", entity.name, target_members[d.member].name, d.name))
        .collect();
    let def_deps: Vec<Vec<usize>> = (0..defs.len())
        .map(|i| (0..defs.len()).filter(|&j| j != i && defs[i].text.contains(&calls[j])).collect())
        .collect();
    // Whole members first, callees before callers; definitions keep their
    // member's source order. Members can depend on each other through
    // different routes; then order the definitions themselves.
    let member_order = crate::graph::dfs_topo(target_members.len(), |m| {
        let mut deps: Vec<usize> = (0..defs.len())
            .filter(|&i| defs[i].member == m)
            .flat_map(|i| def_deps[i].iter().map(|&j| defs[j].member))
            .filter(|&n| n != m)
            .collect();
        deps.dedup();
        deps
    });
    let mut order: Vec<usize> = member_order
        .iter()
        .flat_map(|&m| {
            let defs = &defs;
            (0..defs.len()).filter(move |&i| defs[i].member == m)
        })
        .collect();
    let mut position = vec![0; defs.len()];
    for (p, &i) in order.iter().enumerate() {
        position[i] = p;
    }
    if (0..defs.len()).any(|i| def_deps[i].iter().any(|&j| position[j] > position[i])) {
        order = crate::graph::dfs_topo(defs.len(), |i| def_deps[i].clone());
    }
    let mut k = 0;
    while k < order.len() {
        let member = target_members[defs[order[k]].member];
        let mut run: Vec<&Def> = Vec::new();
        while k < order.len() && target_members[defs[order[k]].member].name == member.name {
            run.push(&defs[order[k]]);
            k += 1;
        }
        emit_member_namespace(&mut out, entity, member, &run.iter().map(|d| (d.name.as_str(), d.text.as_str())).collect::<Vec<_>>(), profile);
    }
    out
}

fn emit_member_namespace(
    out: &mut String,
    entity: &Entity,
    member: &Member,
    defs: &[(&str, &str)],
    profile: LeanProfile,
) {
    out.push_str(&format!(
        "namespace {}.Members.M_{}\n\n",
        entity.name, member.name,
    ));
    let mut def_names: Vec<String> = Vec::new();
    for (name, text) in defs {
        out.push_str(text);
        def_names.push(name.to_string());
    }
    // Register each transform into the `cambrian_member_simp` set so
    // `simp [cambrian_member_simp]` unfolds the post-route member value
    // into its defining arithmetic (see Prelude). Emitted inside the
    // member namespace, so short names suffice. Skipped when
    // `lean.proof_helpers: false` (the tags are proof-assistance only).
    if !def_names.is_empty() && profile.proof_helpers {
        out.push_str(&format!(
            "attribute [cambrian_member_simp] {}\n\n",
            def_names.join(" "),
        ));
    }
    out.push_str(&format!(
        "end {}.Members.M_{}\n\n",
        entity.name, member.name
    ));
}

fn emit_transform_def(
    out: &mut String,
    program: &Program,
    entity: &Entity,
    member: &Member,
    tr: &MemberTransform,
    profile: LeanProfile,
) {
    let route = entity.routes.iter().find(|r| r.name == tr.route_name);
    // `in r()` binds none of `r`'s parameters, but the route still passes
    // every argument, so each one becomes an anonymous binder.
    let route_params: Vec<(String, String)> = match route {
        Some(r) => r
            .params
            .iter()
            .enumerate()
            .map(|(i, rp)| {
                (
                    transform_binder(tr, i, profile),
                    rp.ty.clone().into_lean_string(program, entity, profile),
                )
            })
            .collect(),
        None => Vec::new(),
    };

    // Cambrian phased routes can capture `var x = msg(...) ~> dest` in
    // an earlier phase and reference `x` from a transform body tagged
    // with a later phase. We surface those captures as extra parameters
    // so the transform `def` is well-typed.
    let captured: Vec<(String, String)> = match route {
        Some(r) => phase_captured_vars_before(program, entity, r, tr.phase.as_deref(), profile),
        None => Vec::new(),
    };

    let phase_suffix = match &tr.phase {
        Some(p) => format!("_{}", p),
        None => String::new(),
    };

    let type_ctx = LeanTypeCtx::for_entity(
        program,
        &entity.name,
        &entity.records,
        &entity.enums,
        &entity.type_aliases,
        profile,
    );

    doc_comment(
        out,
        0,
        &format!(
            "Member transform of `{}` for route `{}`{}.",
            member.name,
            tr.route_name,
            tr.phase
                .as_deref()
                .map(|p| format!(" (phase `{}`)", p))
                .unwrap_or_default(),
        ),
    );
    // The default profile passes the route's block (P9: `sys::now` and the
    // block fields read the World's block, which the definition has no other
    // way to see).
    let blk = if profile.predictable { "" } else { " (blk : Cambrian.BlockEnv)" };
    out.push_str(&format!(
        "def {} (s : {}.State) (ctx : Cambrian.MsgCtx){blk} (inst : {}.Identity)",
        lean_decl_ident(&format!("{}{}", tr.route_name, phase_suffix)), entity.name, entity.name,
    ));
    for (name, ty) in &route_params {
        out.push_str(&format!(
            " ({} : {})",
            super::core::types::lean_safe_ident(name),
            ty,
        ));
    }
    for (name, ty) in &captured {
        out.push_str(&format!(
            " ({} : {})",
            super::core::types::lean_safe_ident(name),
            ty,
        ));
    }
    let member_ty = lower_type(&member.ty, &type_ctx);
    let checked_transform = transform_def_fails(program, tr, profile);
    if checked_transform {
        out.push_str(&format!(" : Cambrian.RouteResult ({member_ty}) :=\n"));
    } else {
        out.push_str(&format!(" : {member_ty} :=\n"));
    }

    let mut params_in_scope: HashSet<String> =
        route_params.iter().map(|(n, _)| n.clone()).collect();
    for (n, _) in &captured {
        params_in_scope.insert(n.clone());
    }
    let expr_ctx = LeanExprCtx {
        type_ctx: LeanTypeCtx {
            program: type_ctx.program,
            proof_helpers: type_ctx.proof_helpers,
            use_nat_numerics: type_ctx.use_nat_numerics,
            overflow_panic: type_ctx.overflow_panic,
            use_predictable_profile: type_ctx.use_predictable_profile,
            deterministic_addresses: type_ctx.deterministic_addresses,
            entity_name: type_ctx.entity_name,
            local_records: type_ctx.local_records,
            local_enums: type_ctx.local_enums,
            local_aliases: type_ctx.local_aliases,
        },
        entity,
        local_enums: &entity.enums,
        pure_fns: &program.pure_fns,
        lets: HashSet::new(),
        route_params: params_in_scope,
        route_name: Some(tr.route_name.clone()),
        phase_name: tr.phase.clone(),
        route_arg_names: route_params.iter().map(|(n, _)| n.clone()).collect(),
        in_transform: true,
        state_var: "s".to_string(),
        derived_helpers: std::collections::HashSet::new(),
        world_var: None,
        instance_var: Some("inst".to_string()),
        qualified_instances: std::collections::HashMap::new(),
        deploy_bindings: std::collections::HashMap::new(),
        hashmap_idents: std::collections::HashSet::new(),
        nat_idents: std::collections::HashSet::new(),
        trace_acc_var: None,
        expected_bitvec_width: super::expr::bitvec_width_of_type(&member.ty, &type_ctx),
        expected_signed: Some(super::core::types::type_is_signed(&member.ty, &type_ctx)),
        expected_collection: super::expr::collection_shape_of_type(&member.ty, &type_ctx),
        msg_sender_override: None,
        pure_fn: None,
    };
    // Escrow: expand a tuple-pattern `let` in the body so it no longer
    // elaborates to a matcher (`M_<field>.<route>.match_1`). The rewrite is a
    // byte-identical no-op for every body without a tuple-let, so non-tuple
    // members keep the original single-line `push_indent + push_str` framing;
    // only an actually-rewritten (multi-line) body switches to per-line indent.
    // P11b-6f: on the default profile the body prints from the checked IR;
    // validation refuses (X01) a transform it cannot print.
    let checked_body = (!profile.predictable).then(|| {
        checked_transform_body(program, entity, member, tr, profile).unwrap_or_else(|e| {
            panic!("transform of `{}.{}` for `{}`: {e}", entity.name, member.name, tr.route_name)
        })
    });
    let body_expr = if let Some(body) = checked_body {
        body
    } else if checked_transform {
        super::expr::gen_expr_as_route_result(&tr.body, &expr_ctx)
    } else {
        let term = gen_expr(&tr.body, &expr_ctx);
        match (
            super::expr::arith_result_width(&tr.body, &expr_ctx),
            expr_ctx.expected_bitvec_width,
        ) {
            (Some(src), Some(dst)) if src != dst && !type_ctx.use_nat_numerics => {
                super::expr::coerce_result_to_width(&tr.body, &term, dst, &expr_ctx)
            }
            _ => term,
        }
    };
    let rewritten = super::evm::rewrite_member_body(&body_expr, profile.predictable);
    if rewritten != body_expr {
        // Indent every non-blank line by one level (mirror of
        // `lean_route::write_indented`); the leading line is always prefixed.
        let prefix = "  ";
        for (i, line) in rewritten.split_inclusive('\n').enumerate() {
            if i == 0 || !line.trim().is_empty() {
                out.push_str(prefix);
            }
            out.push_str(line);
        }
    } else {
        push_indent(out, 1);
        out.push_str(&body_expr);
    }
    out.push_str("\n\n");
    let _ = (route, member);
}

/// Whether the definition of `member`'s transform for `route` / `phase`
/// returns `RouteResult` (the header's rule).
pub(crate) fn transform_def_fails(program: &Program, tr: &MemberTransform, profile: LeanProfile) -> bool {
    (profile.overflow_panic && !profile.nat_numerics && super::expr::expr_has_checked_binop(&tr.body))
        || super::expr::expr_forces_fail_surface(&tr.body, &program.pure_fns)
        || !profile.predictable && checked_transform_fails(program, tr, profile)
}

/// Whether the checked IR of `tr` holds a node the checked printer lifts and
/// the source alone does not show: an index into a `Vec` (or `bytes`) held by a
/// local (`let xs = m[k]; xs[0]`), or, under `overflow-panic`, a `std::math`
/// result outside its operand type.
fn checked_transform_fails(program: &Program, tr: &MemberTransform, profile: LeanProfile) -> bool {
    let math = profile.overflow_panic && !profile.nat_numerics;
    let Some((entity, member)) = program.entities.iter().find_map(|e| {
        e.members
            .iter()
            .find(|m| m.transforms.iter().any(|t| std::ptr::eq(t, tr)))
            .map(|m| (e, m))
    }) else {
        return false;
    };
    let Some(typed) = super::checked::typed_program(program) else { return false };
    let Some(t) = typed
        .route(&entity.name, &tr.route_name)
        .and_then(|r| r.phases.iter().find(|p| p.name == tr.phase))
        .and_then(|p| p.transforms.iter().find(|t| t.member == member.name))
    else {
        return false;
    };
    let mut exprs: Vec<&crate::ir::checked::TExpr> = Vec::new();
    match &t.update {
        crate::ir::checked::Update::Value(e) | crate::ir::checked::Update::Push(e) => exprs.push(e),
        crate::ir::checked::Update::Map(ops) => {
            for op in ops {
                op.walk(&mut |op| match op {
                    StorageOp::MapInsert(_, k, v) | StorageOp::MapUpdate(_, k, v) => exprs.extend([k, v]),
                    StorageOp::MapRemove(_, e)
                    | StorageOp::Entry(_, e, _)
                    | StorageOp::Alias(_, e, _)
                    | StorageOp::Let(_, e, _)
                    | StorageOp::If(e, ..) => exprs.push(e),
                    StorageOp::MapClear(_) => {}
                });
            }
        }
    }
    exprs
        .iter()
        .any(|e| e.any(&mut |n| {
            matches!(n.kind, crate::ir::checked::TExprKind::VecIndex(..))
                || math && crate::analysis::checked_math_overflows(n)
        }))
}

/// The definition's body from the checked IR on the default profile
/// (P11b-6f), or why the checked printer cannot print it.
pub(crate) fn checked_transform_body(
    program: &Program,
    entity: &Entity,
    member: &Member,
    tr: &MemberTransform,
    profile: LeanProfile,
) -> Result<String, &'static str> {
    let typed = super::checked::typed_program(program).ok_or("the program is not checked")?;
    let ast_route = entity
        .routes
        .iter()
        .find(|r| r.name == tr.route_name)
        .ok_or("a transform of an unknown route")?;
    let route = typed.route(&entity.name, &tr.route_name).ok_or("a route the checked IR does not select")?;
    let phase = route.phases.iter().find(|p| p.name == tr.phase).ok_or("an unknown phase")?;
    let t = phase.transforms.iter().find(|t| t.member == member.name).ok_or("an unchecked transform")?;
    let fail = transform_def_fails(program, tr, profile);
    let route_params: Vec<(String, String)> = (0..ast_route.params.len())
        .map(|i| (transform_binder(tr, i, profile), String::new()))
        .collect();
    let captured = phase_captured_vars_before(program, entity, ast_route, tr.phase.as_deref(), profile);
    let suffix = tr.phase.as_deref().map(|p| format!("_{p}")).unwrap_or_default();
    let mut args = String::new();
    let mut call_args = Vec::new();
    for (n, _) in route_params.iter().chain(&captured) {
        let n = super::core::types::lean_safe_ident(n);
        args.push(' ');
        args.push_str(&n);
        call_args.push(n);
    }
    let named = route_params.iter().all(|(n, _)| n != "_");
    let mut committed = std::collections::HashMap::new();
    for other in &entity.members {
        let Some(otr) = other
            .transforms
            .iter()
            .find(|o| o.route_name == tr.route_name && o.phase == tr.phase)
        else {
            continue;
        };
        if !named {
            continue;
        }
        let call = format!(
            "({}.Members.M_{}.{}{} s ctx blk inst{})",
            entity.name,
            other.name,
            lean_decl_ident(&tr.route_name),
            suffix,
            args
        );
        committed.insert(other.name.clone(), (call, transform_def_fails(program, otr, profile)));
    }
    let identity: Vec<String> = entity.members.iter().filter(|m| m.is_identity).map(|m| m.name.clone()).collect();
    let failing_pures: HashSet<String> = program
        .pure_fns
        .iter()
        .filter(|g| super::expr::pure_fn_forces_fail(g, &program.pure_fns))
        .map(|g| g.name.clone())
        .collect();
    let def = super::checked::TransformDef {
        program,
        entity: &entity.name,
        identity: &identity,
        bindings: &route.bindings,
        nat: profile.nat_numerics,
        overflow_panic: profile.overflow_panic,
        failing_pures: &failing_pures,
        committed,
        call_args,
    };
    super::checked::print_transform_body(&def, t, fail)
}

/// The `<m>_keys := …` field a route writes next to a map member that keeps
/// a key list, from the checked IR (P11b-6f): `None` when the transform
/// leaves the list unchanged. The term is printed in the route's scope, so a
/// route parameter the transform names differently is bound to its name first.
pub(crate) fn checked_keys_field(
    program: &Program,
    entity: &Entity,
    member: &Member,
    route: &Route,
    phase: Option<&str>,
    profile: LeanProfile,
) -> Result<Option<String>, &'static str> {
    let typed = super::checked::typed_program(program).ok_or("the program is not checked")?;
    let checked = typed.route(&entity.name, &route.name).ok_or("a route the checked IR does not select")?;
    let ph = checked.phases.iter().find(|p| p.name.as_deref() == phase).ok_or("an unknown phase")?;
    let t = ph.transforms.iter().find(|t| t.member == member.name).ok_or("an unchecked transform")?;
    let mut renames = String::new();
    for (b, p) in t.params.iter().zip(&route.params) {
        match b {
            crate::ir::checked::Binder::Bind(id) => {
                let name = &checked.bindings[id.0 as usize].name;
                if *name != p.name {
                    renames.push_str(&format!(
                        "let {} := {}; ",
                        super::core::types::lean_safe_ident(name),
                        super::core::types::lean_safe_ident(&p.name)
                    ));
                }
            }
            crate::ir::checked::Binder::Wildcard => {}
            crate::ir::checked::Binder::Tuple(_) => return Err("a tuple transform parameter"),
        }
    }
    let identity: Vec<String> = entity.members.iter().filter(|m| m.is_identity).map(|m| m.name.clone()).collect();
    let failing_pures: HashSet<String> = HashSet::new();
    let def = super::checked::TransformDef {
        program,
        entity: &entity.name,
        identity: &identity,
        bindings: &checked.bindings,
        nat: profile.nat_numerics,
        overflow_panic: profile.overflow_panic,
        failing_pures: &failing_pures,
        committed: std::collections::HashMap::new(),
        call_args: Vec::new(),
    };
    Ok(super::checked::print_keys_update(&def, t)?.map(|k| {
        if renames.is_empty() {
            format!("{}_keys := {k}", member.name)
        } else {
            format!("{}_keys := ({renames}{k})", member.name)
        }
    }))
}

/// Every reason the default-profile Lean printers cannot print a pure fn, a
/// member transform or a key list of `program` (libraries flattened, as
/// codegen sees it). Validation reports each as X01, so codegen never meets
/// one (P11b-6f).
pub(crate) fn lean_lowering_errors(program: &Program, profile: LeanProfile) -> Vec<String> {
    super::checked::set_typed_program(program);
    super::checked::set_failing_pures(program, profile.nat_numerics, profile.overflow_panic, false);
    let mut out = Vec::new();
    let typed = super::checked::typed_program(program).expect("just set");
    for f in &program.pure_fns {
        let Some(c) = typed.pure_fn(None, &f.name) else {
            // A type or constant error is reported under its own code.
            if typed.errors.iter().any(|e| e.owner == f.name && e.code != "X01") {
                continue;
            }
            let why = match typed.unselected.iter().find(|u| u.library.is_none() && u.name == f.name) {
                Some(u) => match u.reason {
                    crate::ir::checked::Rejection::StorageSignature => {
                        "a map inside another type in its signature".to_string()
                    }
                    crate::ir::checked::Rejection::Form(form) => form.to_string(),
                },
                None => match typed.errors.iter().find(|e| e.owner == f.name) {
                    Some(e) => format!("{}: {}", e.code, e.message),
                    None => "it is not checked".to_string(),
                },
            };
            out.push(format!("`{}`: this `pure fn` has no Lean lowering ({why})", f.name));
            continue;
        };
        let failing: HashSet<String> = program
            .pure_fns
            .iter()
            .filter(|g| super::expr::pure_fn_forces_fail(g, &program.pure_fns))
            .map(|g| g.name.clone())
            .collect();
        let fail = failing.contains(&f.name);
        if let Err(e) = super::checked::print_pure_fn_body(program, c, profile.nat_numerics, profile.overflow_panic, &failing, fail) {
            out.push(format!("`{}`: this `pure fn` has no Lean lowering ({e})", f.name));
        }
    }
    // The route printer reads the run's numerics from the codegen flags.
    let saved = (super::use_predictable_profile(), super::use_nat_numerics(), super::use_overflow_panic());
    super::set_use_predictable_profile(false);
    super::set_use_nat_numerics(profile.nat_numerics);
    super::set_use_overflow_panic(profile.overflow_panic);
    for entity in &program.entities {
        for route in &entity.routes {
            if let Some(why) = super::route::checked_route_lowering_error(program, entity, route, profile) {
                out.push(format!("`{}::{}`: the route has no Lean lowering ({why})", entity.name, route.name));
            }
        }
    }
    super::set_use_predictable_profile(saved.0);
    super::set_use_nat_numerics(saved.1);
    super::set_use_overflow_panic(saved.2);
    for entity in &program.entities {
        for member in entity.members.iter().filter(|m| !m.is_identity) {
            for tr in &member.transforms {
                // A route the checked IR does not select is X01 already.
                if typed.route(&entity.name, &tr.route_name).is_none() {
                    continue;
                }
                if let Err(e) = checked_transform_body(program, entity, member, tr, profile) {
                    out.push(format!(
                        "`{}::{}`: the transform of `{}` has no Lean lowering ({e})",
                        entity.name, tr.route_name, member.name
                    ));
                }
                let Some(route) = entity.routes.iter().find(|r| r.name == tr.route_name) else { continue };
                if super::core::map_analysis::member_is_hashmap(member)
                    && super::core::map_analysis::member_needs_keys_list(entity, &member.name)
                {
                    if let Err(e) = checked_keys_field(program, entity, member, route, tr.phase.as_deref(), profile) {
                        out.push(format!(
                            "`{}::{}`: the key list of `{}` has no Lean lowering ({e})",
                            entity.name, tr.route_name, member.name
                        ));
                    }
                }
            }
        }
    }
    out
}

/// Collect every `var x = msg(args) ~> dest` capture appearing in
/// a phase of `route` that lies strictly before `current_phase`. The
/// returned `(name, lean_type)` pairs become extra parameters on
/// member-transform defs tagged with `current_phase`.
pub(crate) fn phase_captured_vars_before(
    program: &Program,
    entity: &Entity,
    route: &Route,
    current_phase: Option<&str>,
    profile: LeanProfile,
) -> Vec<(String, String)> {
    use crate::ast::{RouteAction, RouteBody};
    let phases = match &route.body {
        RouteBody::Phased(p) => p.as_slice(),
        _ => return Vec::new(),
    };
    let Some(cur) = current_phase else {
        return Vec::new();
    };
    let mut out: Vec<(String, String)> = Vec::new();
    let mut seen: HashSet<String> = HashSet::new();
    for ph in phases {
        if ph.name == cur {
            break;
        }
        for action in &ph.actions {
            if let RouteAction::VarCall {
                name,
                message,
                dest,
                ..
            } = action
            {
                if !seen.insert(name.clone()) {
                    continue;
                }
                let ty = captured_var_lean_type(message, dest, entity, route, program, profile);
                out.push((name.clone(), ty));
            }
        }
    }
    out
}

fn captured_var_lean_type(
    message: &str,
    dest: &crate::ast::Expr,
    entity: &Entity,
    route: &Route,
    program: &Program,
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
    let target = classify_dest(dest, entity, route, program);
    let target_entity = match &target {
        SendTarget::SameEntity { .. } => Some(entity.name.as_str()),
        SendTarget::CrossEntity { entity: e, .. } | SendTarget::DynamicTyped { entity: e, .. } => {
            Some(e.as_str())
        }
        SendTarget::DynamicUntyped { .. } | SendTarget::ExternEntity { .. } | SendTarget::Raw => {
            None
        }
    };
    let lookup = |ent_name: &str| -> Option<String> {
        let ent = program.entities.iter().find(|e| e.name == ent_name)?;
        let r = ent.routes.iter().find(|r| r.name == message)?;
        r.return_type.as_ref().map(|t| lower_type(t, &ctx))
    };
    if let Some(en) = target_entity {
        if let Some(ty) = lookup(en) {
            return ty;
        }
    }
    // An extern route declares its own return type. The predictable profile
    // is frozen and keeps the program-wide fallback below.
    if let SendTarget::ExternEntity { entity: ext_name } = &target {
        if !profile.predictable {
            let ty = program
                .extern_entities
                .iter()
                .find(|x| x.name == *ext_name)
                .and_then(|x| x.routes.iter().find(|r| r.name == message))
                .and_then(|r| r.return_type.as_ref());
            if let Some(t) = ty {
                return lower_type(t, &ctx);
            }
        }
    }
    // Fall back: find *some* in-program entity exposing this route.
    for e in &program.entities {
        if let Some(ty) = lookup(&e.name) {
            return ty;
        }
    }
    // Final fallback — `Cambrian.U256` is the most common return type
    // for read-only views (`balanceOf`, `getVotes`); a wrong choice
    // here surfaces as a Lean type error at the call site.
    "Cambrian.U256".to_string()
}

/// The definition's binder for route argument `i`. A transform that does not
/// name the argument (`in r()`, `in r(_)`) still receives it; the default
/// profile names it `_aᵢ`, a spelling no source identifier has, so a sibling's
/// `^m` can pass it on. The predictable profile keeps `_`.
fn transform_binder(tr: &MemberTransform, i: usize, profile: LeanProfile) -> String {
    let b = tr.params.get(i).map(pattern_binder).unwrap_or_else(|| "_".to_string());
    if b == "_" && !profile.predictable {
        format!("_a{}", subscript(i))
    } else {
        b
    }
}

fn subscript(i: usize) -> String {
    i.to_string().chars().map(|c| char::from_u32('₀' as u32 + c.to_digit(10).unwrap()).unwrap()).collect()
}

fn pattern_binder(pat: &Pattern) -> String {
    match pat {
        Pattern::Ident(name) => name.clone(),
        Pattern::Wildcard => "_".to_string(),
        // Tuple/Some/None/Deref destructuring in member-transform
        // params is uncommon in P1 fixtures; keep a stable binder
        // name and let the validator catch genuinely unsupported
        // shapes.
        Pattern::Tuple(_) => "_".to_string(),
        Pattern::Some(_) => "_".to_string(),
        Pattern::None => "_".to_string(),
        Pattern::Deref(inner) => pattern_binder(inner),
    }
}

// Tiny extension trait so we can inline `lower_type` calls without
// repeating the LeanTypeCtx construction at every call site.
trait IntoLeanString {
    fn into_lean_string(self, program: &Program, entity: &Entity, profile: LeanProfile) -> String;
}

impl IntoLeanString for crate::ast::Type {
    fn into_lean_string(self, program: &Program, entity: &Entity, profile: LeanProfile) -> String {
        let ctx = LeanTypeCtx::for_entity(
            program,
            &entity.name,
            &entity.records,
            &entity.enums,
            &entity.type_aliases,
            profile,
        );
        lower_type(&self, &ctx)
    }
}
