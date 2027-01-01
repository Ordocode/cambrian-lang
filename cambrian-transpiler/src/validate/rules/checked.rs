// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! Errors of the checker over constants, selected pure functions and selected
//! routes, plus
//! the address rules (C2, C22) over everything the checker does not cover yet.
//!
//! `Y01`–`Y05` are type errors and `E31` is constant evaluation; both are
//! language rules for every EVM-domain target. `X01` is valid Cambrian the
//! target cannot lower: a route the checked IR does not select (C47, on Lean
//! and Solidity), on Solidity a route the checked printer cannot lower, a
//! checked `pure fn` or an inner map's length.

use super::super::registry::ValidateCtx;
use super::super::Diagnostic;
use super::family_runners;

#[allow(dead_code)]
pub const CODES: &[&str] = &["Y01", "Y02", "Y03", "Y04", "Y05", "X01", "E31"];

fn collect_checked(ctx: &ValidateCtx<'_>, diags: &mut Vec<Diagnostic>) {
    let typed = crate::ir::checked::check_program(ctx.program, crate::target::Domain::Evm);
    let unselected: std::collections::HashSet<(Option<String>, String)> = typed
        .unselected
        .iter()
        .map(|u| (u.library.clone(), u.name.clone()))
        .collect();
    let program = ctx.program;
    let checked = program
        .pure_fns
        .iter()
        .map(|f| (None, f.name.clone()))
        .chain(program.libraries.iter().flat_map(|l| {
            l.pure_fns.iter().map(move |f| (Some(l.name.clone()), f.name.clone()))
        }))
        .filter(|k| !unselected.contains(k))
        .collect();
    let checked_routes: std::collections::HashSet<(String, String)> = typed
        .routes
        .iter()
        .map(|r| (r.entity.clone(), r.name.clone()))
        .chain(typed.errors.iter().filter_map(|e| {
            let (entity, route) = e.owner.split_once("::")?;
            Some((entity.to_owned(), route.to_owned()))
        }))
        .collect();
    super::super::entity::check_address_typing(program, &checked, &checked_routes, diags);
    let target = ctx.target.map(|t| t.language());
    let lean = target == Some(crate::target::Language::Lean);
    if ctx.target.map(|t| t.domain()) == Some(crate::target::Domain::Container) {
        super::container_compat::container_unlowerable(program, diags);
    }
    for u in typed.unselected_routes.iter().filter(|_| lean) {
        diags.push(Diagnostic::error(
            "X01",
            format!("`{}::{}`: this route has no Lean lowering ({})", u.entity, u.name, u.reason),
        ));
    }
    if lean {
        fallible_temporal_refs(program, ctx.lean, diags);
    }
    // P11b-6f: the default Lean profile prints pure fns, member transforms and
    // key lists only from the checked IR; one it cannot print is refused here,
    // so codegen has no fallback.
    if lean && !ctx.lean.predictable {
        let erased = crate::codegen::lean::core::pure::resolve_library_refs(program);
        let profile = crate::codegen::lean::LeanProfile {
            nat_numerics: ctx.lean.nat,
            overflow_panic: ctx.lean.overflow_panic,
            predictable: false,
            ..crate::codegen::lean::LeanProfile::DEFAULT
        };
        // A transform the specific rules above already refused keeps their
        // message only.
        let refused: Vec<String> = diags
            .iter()
            .filter(|d| d.code == "X01")
            .filter_map(|d| {
                let (head, rest) = d.message.split_once(": the transform of `")?;
                let member = rest.split('`').next()?;
                Some(format!("{head}: the transform of `{member}`"))
            })
            .collect();
        for why in crate::codegen::lean::lean_lowering_errors(&erased, profile) {
            if refused.iter().any(|r| why.starts_with(r.as_str())) {
                continue;
            }
            diags.push(Diagnostic::error("X01", why));
        }
    }
    // Specification declarations on the checked IR (P11b-6e-2): the same type
    // rules as routes, on every EVM-domain target.
    if lean || target == Some(crate::target::Language::Solidity) {
        let specs = crate::ir::checked::check_specs(program, crate::target::Domain::Evm);
        for e in specs.errors {
            let d = Diagnostic::error(e.code, format!("{}: {}", e.owner, e.message));
            diags.push(match e.span {
                Some(span) => d.with_span(span),
                None => d,
            });
        }
        // Lean prints specification expressions from the checked IR too
        // (P11b-6e-4, default profile): a position the Lean frame cannot print
        // is X01; one that can fail is L19's (`total_boundary`).
        if lean && !ctx.lean.predictable {
            crate::codegen::lean::core::map_analysis::set_spec_iterated_maps(Some(program));
            let failing_pures = crate::codegen::lean::checked::checked_failing_pures(program, ctx.lean.nat, ctx.lean.overflow_panic);
            for spec in &specs.specs {
                let trace = spec.owner.starts_with("invariant ") && spec.subject.is_some();
                let mut exprs: Vec<_> = spec.exprs.iter().collect();
                exprs.sort_by_key(|(id, _)| id.span().map(|s| s.start));
                for (id, e) in exprs {
                    let status = crate::codegen::lean::checked::spec_term_status(
                        e,
                        program,
                        spec.subject.as_deref().unwrap_or(""),
                        &spec.bindings,
                        ctx.lean.nat,
                        ctx.lean.overflow_panic,
                        &failing_pures,
                        trace,
                    );
                    if let Err(why) = status.or_else(|w| if w == "a term that can fail" { Ok(()) } else { Err(w) }) {
                        let d = Diagnostic::error("X01", format!("{}: this expression has no Lean lowering in a specification ({why})", spec.owner));
                        diags.push(match id.span() {
                            Some(span) => d.with_span(span),
                            None => d,
                        });
                    }
                }
            }
        }
        // The Foundry harness prints specification expressions from the
        // checked IR (P11b-6e-3): one it cannot print is refused, not printed as 0.
        if target == Some(crate::target::Language::Solidity) {
            // The harness writes a pin as one storage word (a map pin as one
            // word per entry): a member whose type, once its aliases are
            // resolved, is not a word (`String` / `bytes`, a record, an
            // `Option`, a payload enum, a vector, a tuple) has no pin lowering.
            // An identity pin is a deploy argument instead, which takes any
            // value but a `String` / `bytes` one.
            let expanded = crate::codegen::solidity::core::alias::expand_type_aliases(program);
            let member_ty = |entity: &str, member: &str| {
                expanded
                    .entities
                    .iter()
                    .find(|e| e.name == entity)
                    .and_then(|e| e.members.iter().find(|m| m.name == member).map(|m| (e, m.ty.clone(), m.is_identity)))
            };
            let dynamic = |entity: &str, member: &str| {
                member_ty(entity, member).is_some_and(|(e, ty, identity)| match identity {
                    true => matches!(&ty, crate::ast::Type::Simple(t) if matches!(t.as_str(), "String" | "string" | "bytes" | "CamData")),
                    false => !harness_word_type(&expanded, e, &ty),
                })
            };
            let mut pinned: Vec<(String, &str, &[(String, crate::ast::Expr)])> = Vec::new();
            for t in &program.tests {
                pinned.push((format!("test \"{}\"", t.name), &t.entity_name, &t.init_state));
            }
            for f in &program.fuzz_tests {
                pinned.push((format!("fuzz \"{}\"", f.name), &f.entity_name, &f.init_state));
            }
            for p in &program.properties {
                pinned.push((format!("property \"{}\"", p.name), &p.entity_name, &p.init_state));
                for i in &p.instances {
                    pinned.push((format!("property \"{}\"", p.name), &p.entity_name, &i.init_state));
                }
            }
            for inv in &program.invariants {
                for i in &inv.instances {
                    pinned.push((format!("invariant \"{}\"", inv.name), &i.entity, &i.init));
                }
            }
            // `deploy x = E(..) with { .. }` pins the peer's storage the same way.
            let peer_bodies = program.tests.iter().map(|t| (format!("test \"{}\"", t.name), &t.body))
                .chain(program.fuzz_tests.iter().map(|f| (format!("fuzz \"{}\"", f.name), &f.body)))
                .chain(program.properties.iter().map(|p| (format!("property \"{}\"", p.name), &p.body)));
            for (owner, body) in peer_bodies {
                for step in body {
                    if let crate::ast::TestStep::DeployPeer { entity, init_state, .. } = step {
                        pinned.push((owner.clone(), entity, init_state));
                    }
                }
            }
            for (owner, entity, pins) in pinned {
                for (member, _) in pins {
                    if dynamic(entity, member) {
                        diags.push(Diagnostic::error(
                            "X01",
                            format!("{owner}: the pin `{member}` has no Solidity lowering in a test contract (a `{}` member is not one storage word)", crate::pretty::fmt_type(&member_ty(entity, member).unwrap().1)),
                        ));
                    }
                }
            }
            // An invariant's `forall` start state samples each member as one
            // random storage word.
            for inv in &program.invariants {
                for i in &inv.instances {
                    let Some(e) = program.entities.iter().find(|x| x.name == i.entity) else { continue };
                    for m in crate::codegen::evm_test_codegen::forall_dynamic_fields(e, i) {
                        if dynamic(&e.name, &m.name) {
                            diags.push(Diagnostic::error(
                                "X01",
                                format!(
                                    "invariant \"{}\": the forall start state of `{}.{}` has no Solidity lowering in a test contract (a `{}` member is not one storage word)",
                                    inv.name,
                                    e.name,
                                    m.name,
                                    crate::pretty::fmt_type(&member_ty(&e.name, &m.name).unwrap().1)
                                ),
                            ));
                        }
                    }
                }
            }
            let mut harness_ctx = crate::codegen::solidity::EvmCtx::build(program, ctx.deterministic, true);
            harness_ctx.test_harness = true;
            // A map pin replaces the map (as on Lean); the harness clears what
            // the constructor wrote through the map's key list. A map with no
            // key list whose constructor writes entries cannot be cleared.
            let ctor_writes = |e: &crate::ast::Entity, m: &crate::ast::Member| {
                let init = e.routes.iter().find(|r| r.is_init || r.name == "constructor").map(|r| r.name.as_str());
                m.transforms.iter().any(|t| {
                    Some(t.route_name.as_str()) == init
                        && !matches!(&t.body.kind, crate::ast::ExprKind::EmptyCollection)
                        && !matches!(&t.body.kind, crate::ast::ExprKind::RecordConstruct(n, f) if f.is_empty() && (n.is_empty() || n == "__HashMap"))
                })
            };
            let mut map_pins: Vec<(String, &str, &[(String, crate::ast::Expr)])> = Vec::new();
            for t in &program.tests {
                map_pins.push((format!("test \"{}\"", t.name), &t.entity_name, &t.init_state));
            }
            for f in &program.fuzz_tests {
                map_pins.push((format!("fuzz \"{}\"", f.name), &f.entity_name, &f.init_state));
            }
            for p in &program.properties {
                map_pins.push((format!("property \"{}\"", p.name), &p.entity_name, &p.init_state));
                for i in &p.instances {
                    map_pins.push((format!("property \"{}\"", p.name), &p.entity_name, &i.init_state));
                }
            }
            for inv in &program.invariants {
                for i in &inv.instances {
                    map_pins.push((format!("invariant \"{}\"", inv.name), &i.entity, &i.init));
                }
            }
            // `deploy x = E(..) with { .. }` pins a peer the same way.
            let bodies = program.tests.iter().map(|t| (format!("test \"{}\"", t.name), &t.body))
                .chain(program.fuzz_tests.iter().map(|f| (format!("fuzz \"{}\"", f.name), &f.body)))
                .chain(program.properties.iter().map(|p| (format!("property \"{}\"", p.name), &p.body)));
            for (owner, body) in bodies {
                for step in body {
                    if let crate::ast::TestStep::DeployPeer { entity, init_state, .. } = step {
                        map_pins.push((owner.clone(), entity, init_state));
                    }
                }
            }
            for (owner, entity, pins) in map_pins {
                let Some(e) = program.entities.iter().find(|x| x.name == entity) else { continue };
                for (member, _) in pins {
                    let Some(m) = e.members.iter().find(|x| &x.name == member) else { continue };
                    let is_map = matches!(&m.ty, crate::ast::Type::Generic(n, _) if n == "HashMap");
                    // A `string` / `bytes` key is not one word of the
                    // member's key list.
                    let dynamic_key = matches!(&m.ty, crate::ast::Type::Generic(n, ps) if n == "HashMap"
                        && ps.first().is_some_and(|k| {
                            matches!(crate::codegen::solidity::core::types::sol_type(k, false).as_str(), "string" | "bytes")
                        }));
                    if is_map && dynamic_key && harness_ctx.hashmap_member_is_iterated(e, member) {
                        diags.push(Diagnostic::error(
                            "X01",
                            format!("{owner}: the pin `{member}` has no Solidity lowering in a test contract (its `String` / `bytes` keys do not fit the map's key list)"),
                        ));
                    }
                    if is_map && ctor_writes(e, m) && !harness_ctx.hashmap_member_is_iterated(e, member) {
                        diags.push(Diagnostic::error(
                            "X01",
                            format!("{owner}: the pin `{member}` has no Solidity lowering in a test contract (a map pin replaces the map, and `{member}` keeps no key list to clear what the constructor writes)"),
                        ));
                    }
                }
            }
            let typed_specs = crate::ir::checked::check_program(program, crate::target::Domain::Evm);
            let invariant_checks: std::collections::HashSet<crate::ast::ExprId> =
                program.invariants.iter().flat_map(|inv| inv.checks.iter().map(|c| c.id)).collect();
            let hosting = crate::codegen::evm_test_codegen::spec_hosting_positions(program);
            for spec in &specs.specs {
                let mut exprs: Vec<_> = spec.exprs.iter().collect();
                exprs.sort_by_key(|(id, _)| id.span().map(|s| s.start));
                for (id, e) in exprs {
                    // An invariant `check` the frame cannot print is I17's
                    // (`evm_predicate`): its entity's harness may run it.
                    if invariant_checks.contains(id) {
                        continue;
                    }
                    let printable = crate::codegen::solidity::core::checked::spec_printable(e).and_then(|()| {
                        let hosted = spec.owner.starts_with("invariant ") || hosting.contains(id);
                        if !hosted
                            && crate::codegen::solidity::core::checked::spec_needs_statements(
                                e,
                                &spec.bindings,
                                spec.subject.as_deref().unwrap_or(""),
                                &typed_specs.total_fns,
                                &harness_ctx,
                            )
                        {
                            Err("its operands need evaluation-order statements, which a test step cannot host yet")
                        } else {
                            Ok(())
                        }
                    });
                    if let Err(why) = printable {
                        let d = Diagnostic::error("X01", format!("{}: this expression has no Solidity lowering in a test contract ({why})", spec.owner));
                        diags.push(match id.span() {
                            Some(span) => d.with_span(span),
                            None => d,
                        });
                    }
                }
                // A form the checker does not type has no harness lowering
                // either (P11b-6e-3d; retires T40). An invariant has no other
                // printer for any position.
                let invariant = spec.owner.starts_with("invariant ");
                for (id, why) in &spec.unchecked {
                    if invariant || matches!(*why, "cam_encode" | "address_of" | "map literal") {
                        let d = Diagnostic::error("X01", format!("{}: this expression has no Solidity lowering in a test contract ({why})", spec.owner));
                        diags.push(match id.span() {
                            Some(span) => d.with_span(span),
                            None => d,
                        });
                    }
                }
            }
        }
    }
    let solidity = target == Some(crate::target::Language::Solidity);
    let captures = if solidity { crate::codegen::solidity::core::alias::alias_captures(program) } else { Vec::new() };
    for (scope, alias, name) in &captures {
        diags.push(Diagnostic::error(
            "X01",
            format!(
                "{scope} uses the program alias `{alias}`, whose type mentions `{name}`, and declares its own `{name}`; \
                 Solidity spells the alias out, so there the name would mean the local `{name}`. Rename one of them"
            ),
        ));
    }
    // EVM routes print only through the checked printer (P11b-6d, C47), over
    // the program with type aliases expanded, as EVM codegen checks it.
    let sol = solidity.then(|| {
        let expanded = crate::codegen::solidity::core::alias::expand_type_aliases(program);
        let typed = crate::ir::checked::check_program(&*expanded, crate::target::Domain::Evm);
        (expanded, typed)
    });
    for u in sol.iter().flat_map(|(_, t)| &t.unselected_routes) {
        diags.push(Diagnostic::error(
            "X01",
            format!("`{}::{}`: this route has no Solidity lowering ({})", u.entity, u.name, u.reason),
        ));
    }
    if let Some((expanded, sol_typed)) = sol.as_ref().filter(|_| typed.errors.is_empty() && captures.is_empty()) {
        for (entity, route, why) in
            crate::codegen::solidity::evm::route::solidity_route_declines(&**expanded, sol_typed)
        {
            diags.push(Diagnostic::error(
                "X01",
                format!("`{entity}::{route}`: this route has no Solidity lowering ({why})"),
            ));
        }
    }
    for u in typed.unselected.iter().filter(|_| solidity) {
        // A map inside another type in the signature is V78 (C38).
        let crate::ir::checked::Rejection::Form(form) = &u.reason else { continue };
        let owner = match &u.library {
            Some(l) => format!("{l}::{}", u.name),
            None => u.name.clone(),
        };
        diags.push(Diagnostic::error(
            "X01",
            format!("`{owner}`: this `pure fn` has no Solidity lowering ({form})"),
        ));
    }
    // `std::str::parse_*` prints on Solidity only as a `match` subject; Lean
    // prints it anywhere (P11b-6f moved this refusal out of the checker).
    if solidity {
        let mut owned: Vec<(String, &crate::ir::checked::TExpr)> = Vec::new();
        for f in &typed.pure_fns {
            let owner = match &f.library {
                Some(l) => format!("{l}::{}", f.name),
                None => f.name.clone(),
            };
            owned.push((owner, &f.body));
        }
        for r in &typed.routes {
            for e in route_exprs(r) {
                owned.push((format!("{}::{}", r.entity, r.name), e));
            }
        }
        let specs = crate::ir::checked::check_specs(program, crate::target::Domain::Evm);
        for spec in &specs.specs {
            for e in spec.exprs.values() {
                owned.push((spec.owner.clone(), e));
            }
        }
        for (owner, e) in owned {
            if let Some(at) = parse_outside_match(e) {
                let d = Diagnostic::error(
                    "X01",
                    format!("`{owner}`: `std::str::parse_*` has a Solidity lowering only as a `match` subject"),
                );
                diags.push(match at.span() {
                    Some(span) => d.with_span(span),
                    None => d,
                });
            }
        }
    }
    for r in typed.routes.iter().filter(|_| solidity) {
        if route_exprs(r).into_iter().any(crate::codegen::solidity::core::checked::lists_inner_map) {
            diags.push(Diagnostic::error(
                "X01",
                format!(
                    "`{}::{}`: the length or keys of an inner map have no Solidity lowering (only a member map keeps a key array)",
                    r.entity, r.name
                ),
            ));
        }
    }
    // The checker's other X01s are Solidity forms; on Lean only a route's
    // stops its lowering (C47).
    let is_route = |owner: &str| {
        owner.split_once("::").is_some_and(|(e, r)| {
            program.entities.iter().any(|x| x.name == e && x.routes.iter().any(|y| y.name == r))
        })
    };
    for e in typed
        .errors
        .into_iter()
        .filter(|e| e.code != "V20" && (solidity || e.code != "X01" || (lean && is_route(&e.owner))))
    {
        let d = if e.code == "X01" && !solidity {
            Diagnostic::error("X01", format!("`{}`: this route has no Lean lowering ({})", e.owner, e.message))
        } else {
            Diagnostic::error(e.code, format!("`{}`: {}", e.owner, e.message))
        };
        diags.push(match e.span {
            Some(span) => d.with_span(span),
            None => d,
        });
    }
}

/// A type the Foundry harness writes as one storage word: an integer, a
/// `bool`, an address, a fixed-size `bytesN`, a unit enum; a map pin is
/// written entry by entry. `ty` has its aliases resolved.
fn harness_word_type(program: &crate::ast::Program, entity: &crate::ast::Entity, ty: &crate::ast::Type) -> bool {
    use crate::ast::Type;
    match ty {
        Type::TypedAddress(_) => true,
        Type::Generic(n, _) => n == "HashMap",
        Type::Tuple(_) => false,
        Type::Simple(n) => {
            if entity.records.iter().any(|r| &r.name == n) || program.records.iter().any(|r| &r.name == n) {
                return false;
            }
            if let Some(d) = entity.enums.iter().chain(&program.enums).find(|d| &d.name == n) {
                return !crate::codegen::solidity::core::state::is_payload_enum(d);
            }
            !matches!(crate::codegen::solidity::core::types::sol_type(ty, false).as_str(), "string" | "bytes")
        }
    }
}

family_runners! {
    "checked", collect_checked,
    run_y01 => "Y01",
    run_y02 => "Y02",
    run_y03 => "Y03",
    run_y04 => "Y04",
    run_y05 => "Y05",
    run_x01 => "X01",
    run_e31 => "E31",
}

/// On Lean a member transform is printed by the legacy member printer, which
/// decides a transform's failure from its own body: `^m` naming a transform of
/// the same route and phase that can fail would read a `RouteResult` as a value.
fn fallible_temporal_refs(
    program: &crate::ast::Program,
    lean: crate::analysis::LeanSettings,
    diags: &mut Vec<Diagnostic>,
) {
    use crate::ast::{Expr, ExprKind};
    use crate::codegen::lean::expr::{expr_forces_fail_surface_with_nat, expr_has_checked_binop};
    let fails = |body: &Expr| {
        (lean.overflow_panic && !lean.nat && expr_has_checked_binop(body))
            || expr_forces_fail_surface_with_nat(body, &program.pure_fns, lean.nat)
    };
    fn refs(e: &Expr, out: &mut Vec<String>) {
        if let ExprKind::TemporalRef(n) = &e.kind {
            out.push(n.clone());
        }
        crate::analysis::route_facts::walk_expr_children(e, &mut |c| refs(c, out));
    }
    for entity in &program.entities {
        for member in &entity.members {
            for t in &member.transforms {
                let mut named = Vec::new();
                refs(&t.body, &mut named);
                named.sort_unstable();
                named.dedup();
                for n in named {
                    let failing = entity.members.iter().filter(|m| m.name == *n).flat_map(|m| &m.transforms).any(|u| {
                        u.route_name == t.route_name && u.phase == t.phase && fails(&u.body)
                    });
                    if failing {
                        diags.push(Diagnostic::error(
                            "X01",
                            format!(
                                "`{}::{}`: the transform of `{}` reads `^{n}`, whose transform for this route can fail; a member transform has no Lean lowering for that yet",
                                entity.name, t.route_name, member.name
                            ),
                        ));
                    }
                }
            }
        }
    }
}

/// A `std::str::parse_*` call that is not the subject of a `match`.
fn parse_outside_match(e: &crate::ir::checked::TExpr) -> Option<crate::ast::ExprId> {
    use crate::analysis::builtin_registry::BuiltinId;
    use crate::ir::checked::{Callee, TExprKind};
    let is_parse = |x: &crate::ir::checked::TExpr| matches!(x.kind, TExprKind::Call(Callee::Builtin(BuiltinId::Parse { .. }), _));
    if is_parse(e) {
        return Some(e.id);
    }
    if let TExprKind::Match(subject, _) = &e.kind {
        if is_parse(subject) {
            return subject
                .children()
                .into_iter()
                .chain(e.children().into_iter().filter(|c| !std::ptr::eq(*c, &**subject)))
                .find_map(parse_outside_match);
        }
    }
    e.children().into_iter().find_map(parse_outside_match)
}

/// Every expression of a checked route: guards, member transforms, actions.
fn route_exprs(r: &crate::ir::checked::CheckedRoute) -> Vec<&crate::ir::checked::TExpr> {
    use crate::ir::checked::{action_exprs, Guard, Sender, Update};
    use crate::ir::place::{Place, StorageOp};
    let mut out = Vec::new();
    for g in r.guards.iter().chain(r.phases.iter().flat_map(|p| &p.guards)) {
        match g {
            Guard::Where { cond, .. } => out.push(cond),
            Guard::From { sender: Sender::Entity { args, .. }, .. } => out.extend(args),
            Guard::From { .. } => {}
        }
    }
    fn place<'r>(p: &'r Place<crate::ir::checked::TExpr>, out: &mut Vec<&'r crate::ir::checked::TExpr>) {
        if let Place::Index(base, k) = p {
            place(base, out);
            out.push(k);
        }
    }
    fn ops<'r>(
        ops_: &'r [StorageOp<crate::ir::checked::TExpr, crate::ir::checked::Binder>],
        out: &mut Vec<&'r crate::ir::checked::TExpr>,
    ) {
        for op in ops_ {
            match op {
                StorageOp::MapInsert(p, k, v) | StorageOp::MapUpdate(p, k, v) => {
                    place(p, out);
                    out.extend([k, v]);
                }
                StorageOp::MapRemove(p, k) => {
                    place(p, out);
                    out.push(k);
                }
                StorageOp::MapClear(p) => place(p, out),
                StorageOp::Entry(p, k, inner) => {
                    place(p, out);
                    out.push(k);
                    ops(inner, out);
                }
                StorageOp::Alias(_, v, inner) | StorageOp::Let(_, v, inner) => {
                    out.push(v);
                    ops(inner, out);
                }
                StorageOp::If(c, t, f) => {
                    out.push(c);
                    ops(t, out);
                    if let Some(f) = f {
                        ops(f, out);
                    }
                }
            }
        }
    }
    for p in &r.phases {
        for t in &p.transforms {
            match &t.update {
                Update::Value(e) | Update::Push(e) => out.push(e),
                Update::Map(o) => ops(o, &mut out),
            }
        }
        action_exprs(&p.actions, &mut out);
    }
    out
}
