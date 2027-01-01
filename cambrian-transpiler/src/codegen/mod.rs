// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

#[cfg(feature = "rust-targets")]
mod expr;
mod adapter;
#[cfg(feature = "rust-targets")]
mod adapter_rust;
mod types;
#[cfg(feature = "rust-targets")]
mod entity;
#[cfg(feature = "rust-targets")]
mod route;
pub(crate) mod stdlib;
pub(crate) mod std_str;
#[cfg(feature = "rust-targets")]
pub mod ackinacki;
pub mod solidity;
/// Compatibility re-export cluster (legacy `codegen::evm` paths).
pub mod evm {
    pub use super::solidity::evm::{gen_evm_solidity, gen_evm_solidity_opts, gen_evm_solidity_project};
    
    
}
pub(crate) mod evm_harness_factory;
pub mod evm_test_codegen;
#[cfg(feature = "rust-targets")]
pub mod cargo_fuzz_codegen;
pub mod storage_layout;
pub mod test_backend;
pub(crate) mod invariant_harness;
#[cfg(feature = "rust-targets")]
pub mod test_codegen;
pub mod lean;
#[cfg(feature = "rust-targets")]
mod rust_backends;

pub use adapter::{OutputBackend, ActionEmitter, EffectOrdering};
#[cfg(feature = "rust-targets")]
pub use adapter_rust::{SdkAdapter, ContainerAdapter, HostProfile, NativeHost, WasmHost};
#[cfg(feature = "rust-targets")]
pub use ackinacki::{AckiNackiAdapter, AckiNackiWasmHost, gen_solidity, gen_solidity_with_aliases, ackinacki_default_ser_fallback, cambrian_function_id_sig};
#[cfg(feature = "rust-targets")]
pub use rust_backends::{
    AckiNackiBackend, RustBackend, generate, generate_mapped, generate_mapped_primary,
    generate_per_entity, generate_per_entity_mapped,
};
pub use solidity::{gen_evm_solidity, gen_evm_solidity_opts, gen_evm_solidity_project};
pub use solidity::{find_unlowered_values, unlowered_value_report, UnloweredValue};
pub use lean::LeanBackend;
#[cfg(feature = "rust-targets")]
pub use expr::gen_expr;
pub use types::{
    gen_type, infer_expr_type, resolve_target_entity, extract_send_options,
    default_ser_be, is_complex_type, compute_default_state_hex,
    is_complex_rust_type, cambrian_function_id,
};

use crate::ast::ExprKind;
use crate::ast::*;
use crate::project::Project;
#[cfg(feature = "rust-targets")]
use crate::sourcemap::SourceMapper;
use std::collections::HashMap;


// ---------------------------------------------------------------------------
// Codegen context (replaces former thread-local state)
// ---------------------------------------------------------------------------

pub struct CodegenCtx {
    pub alias_map: HashMap<String, Type>,
    pub entity_routes: HashMap<String, HashMap<String, Vec<Type>>>,
    pub entity_init_routes: HashMap<String, String>,
    /// Program-scope event parameter types, resolved against program-scope aliases.
    pub program_events: HashMap<String, Vec<Type>>,
}

impl CodegenCtx {
    pub fn new(program: &Program) -> Self {
        let mut entity_routes = HashMap::new();
        let mut entity_init_routes = HashMap::new();
        for entity in &program.entities {
            let mut routes: HashMap<String, Vec<Type>> = HashMap::new();
            for route in &entity.routes {
                let param_types: Vec<Type> = route.params.iter().map(|p| p.ty.clone()).collect();
                if route.is_init || route.name == "constructor" {
                    entity_init_routes.insert(entity.name.clone(), route.name.clone());
                }
                if route.name == "constructor" {
                    routes.insert("constructor".to_string(), param_types);
                } else {
                    routes.insert(route.name.clone(), param_types);
                }
            }
            entity_routes.insert(entity.name.clone(), routes);
        }
        let program_events = program
            .events
            .iter()
            .map(|e| {
                let tys = e
                    .params
                    .iter()
                    .map(|p| types::resolve_type_with_aliases(&p.ty, &program.type_aliases))
                    .collect();
                (e.name.clone(), tys)
            })
            .collect();
        CodegenCtx {
            alias_map: HashMap::new(),
            entity_routes,
            entity_init_routes,
            program_events,
        }
    }

    pub fn with_aliases(program: &Program, alias_map: HashMap<String, Type>) -> Self {
        let mut ctx = Self::new(program);
        ctx.alias_map = alias_map;
        ctx
    }

    pub fn resolve_type(&self, ty: &Type) -> Type {
        types::resolve_alias(ty, &self.alias_map)
    }

    pub fn lookup_route_types(&self, entity_name: &str, route_name: &str) -> Option<Vec<Type>> {
        self.entity_routes.get(entity_name)
            .and_then(|routes| routes.get(route_name))
            .cloned()
    }

    pub fn lookup_entity_for_route(&self, route_name: &str, exclude_entity: &str) -> Option<String> {
        let mut found: Option<String> = None;
        for (entity_name, routes) in &self.entity_routes {
            if entity_name == exclude_entity { continue; }
            if routes.contains_key(route_name) {
                if found.is_some() { return None; }
                found = Some(entity_name.clone());
            }
        }
        found
    }

    pub fn lookup_init_route(&self, entity_name: &str) -> &str {
        self.entity_init_routes.get(entity_name)
            .map(String::as_str)
            .unwrap_or("constructor")
    }
}

// ---------------------------------------------------------------------------
// Source-map helpers (shared with entity submodule)
// ---------------------------------------------------------------------------

// ===========================================================================
// EvmSolidityBackend — wraps gen_evm_solidity into OutputBackend
// ===========================================================================

pub struct EvmSolidityBackend {
    pub deterministic_addresses: bool,
}

impl OutputBackend for EvmSolidityBackend {
    fn gen_program(&self, program: &Program) -> String {
        let code = evm::gen_evm_solidity(program, self.deterministic_addresses);
        match program.entities.first() {
            Some(e) => solidity::core::types::import_self(code, &format!("{}.sol", e.name)),
            None => code,
        }
    }

    fn file_extension(&self) -> &str {
        "sol"
    }

    fn file_name_for_entity(&self, entity_name: &str) -> String {
        format!("src/{}.sol", entity_name)
    }

    fn gen_test_files(&self, program: &Program, _entity_name: &str) -> Vec<(String, String)> {
        let inv_cfg = crate::project::InvariantConfig::default();
        let mut files = evm_test_codegen::generate_evm_tests(program, self.deterministic_addresses, &inv_cfg);
        if !files.is_empty()
            || !program.tests.is_empty()
            || !program.fuzz_tests.is_empty()
            || !program.invariants.is_empty()
        {
            files.push((
                "foundry.toml".to_string(),
                evm_test_codegen::generate_foundry_toml(None, None, None),
            ));
            files.push(("setup.sh".to_string(), evm_test_codegen::generate_setup_sh()));
        }
        files
    }

    fn target_description(&self) -> &str {
        "EVM Solidity"
    }

    fn gen_project(&self, proj: &Project) -> Vec<(String, String)> {
        let det = proj.config.resolved_deterministic_addresses();
        let fuzz_cfg = proj.config.resolved_fuzz();
        let inv_cfg = proj.config.resolved_invariant();
        let mut all_files = Vec::new();

        let allow_ctor_payable = proj.config.resolved_evm().allow_constructor_payable();
        let upgrades = proj.config.resolved_evm().upgrade_plan();
        let code = evm::gen_evm_solidity_project(&proj.merged, det, allow_ctor_payable, &upgrades);
        // Use a `_project.sol` suffix rather than the bare project name
        // to avoid case-insensitive collisions on macOS/Windows when an
        // entity is named the same as the project (e.g. project `governor`
        // and entity `Governor` would otherwise both want `src/governor.sol`).
        let project_file = format!("_{}_project.sol", proj.name());
        let code = solidity::core::types::import_self(code, &project_file);
        all_files.push((format!("src/{}", project_file), code));

        // Test files import per-entity (`../src/<Entity>.sol`), so emit
        // a thin stub for each entity that re-exports the project file
        // via `import` (Solidity propagates imported symbols transitively).
        for entity in &proj.merged.entities {
            let stub = format!(
                "// SPDX-License-Identifier: UNLICENSED\npragma solidity ^0.8.24;\n// Auto-generated stub: re-exports {} from the combined project file.\nimport \"./{}\";\n",
                entity.name, project_file,
            );
            all_files.push((format!("src/{}.sol", entity.name), stub));
        }

        let test_files = evm_test_codegen::generate_evm_tests_for_upgrades(
            &proj.merged,
            det,
            &inv_cfg,
            Some(proj.name().as_str()),
            false,
            &upgrades,
            allow_ctor_payable,
        );
        all_files.extend(test_files);

        // Every project gets a `foundry.toml`, so its `deploy` profile exists
        // even when there is nothing to test; `setup.sh` (forge-std) only
        // comes with tests.
        let has_tests = !proj.merged.tests.is_empty()
            || !proj.merged.fuzz_tests.is_empty()
            || !proj.merged.invariants.is_empty();
        {
            let foundry_config = proj.config.foundry.as_ref();
            // Align `[profile.default.invariant].fail_on_revert` with
            // the per-decl flag: if *any* invariant in the program is
            // declared `#[fail_on_revert]`, the runner-level setting
            // is set to true so reverts surface in the test report.
            let any_fail_on_revert = proj.merged.invariants.iter().any(|i| i.fail_on_revert);
            let mut effective_inv = inv_cfg.clone();
            if any_fail_on_revert {
                effective_inv.fail_on_revert = true;
            }
            all_files.push((
                "foundry.toml".to_string(),
                evm_test_codegen::generate_foundry_toml(
                    foundry_config,
                    Some(&fuzz_cfg),
                    Some(&effective_inv),
                ),
            ));
            if has_tests {
                all_files.push(("setup.sh".to_string(), evm_test_codegen::generate_setup_sh()));
            }
        }

        all_files
    }
}

// ===========================================================================
// Shared route/transform walker
// ===========================================================================

#[cfg(feature = "rust-targets")]
pub(crate) fn cam_line_comment(sm: Option<&SourceMapper>, span: &Span) -> String {
    match sm {
        Some(mapper) if span.start != 0 || span.end != 0 => {
            format!("// @cam:{}\n", mapper.line_of(span.start))
        }
        _ => String::new(),
    }
}

#[cfg(feature = "rust-targets")]
pub(crate) fn count_lines(s: &str) -> usize {
    s.chars().filter(|&c| c == '\n').count()
}

/// A resolved member transform: the member being transformed, the transform
/// definition, and optionally which phase it belongs to.
pub struct ResolvedTransform<'a> {
    pub member: &'a Member,
    pub transform: &'a MemberTransform,
    pub phase: Option<&'a str>,
}

/// Collect all member transforms for a given route, optionally filtered to a
/// specific phase. If `phase_filter` is `None`, returns transforms that have
/// **no** phase annotation (unphased transforms). If `phase_filter` is
/// `Some(name)`, returns transforms annotated with that phase.
///
/// Returns the results in entity member declaration order (stable for
/// deterministic codegen).
pub fn collect_transforms<'a>(
    entity: &'a Entity,
    route_name: &str,
    phase_filter: Option<&str>,
) -> Vec<ResolvedTransform<'a>> {
    entity.members.iter()
        .filter(|m| !m.is_identity)
        .flat_map(|m| m.transforms.iter()
            .filter(move |t| t.route_name == route_name)
            .filter(move |t| match phase_filter {
                None => t.phase.is_none(),
                Some(name) => t.phase.as_deref() == Some(name),
            })
            .map(move |t| ResolvedTransform {
                member: m,
                transform: t,
                phase: t.phase.as_deref(),
            })
        )
        .collect()
}

/// Collect **all** transforms for a route (phased and unphased) in entity
/// member declaration order.
pub fn collect_all_transforms<'a>(
    entity: &'a Entity,
    route_name: &str,
) -> Vec<ResolvedTransform<'a>> {
    entity.members.iter()
        .filter(|m| !m.is_identity)
        .flat_map(|m| m.transforms.iter()
            .filter(move |t| t.route_name == route_name)
            .map(move |t| ResolvedTransform {
                member: m,
                transform: t,
                phase: t.phase.as_deref(),
            })
        )
        .collect()
}

/// A member read an outbound effect performs against state the enclosing
/// phase is about to commit over, captured into a local ahead of the
/// `{ s with … }` / storage commit.
///
/// A phase is atomic: its member transforms and its effects all observe the
/// state as it stood when the phase began. The transforms already do (each is
/// a function of the pre-phase state); effects are emitted *after* the commit
/// (checks-effects-interactions), so every read of a same-phase-committed
/// member must be snapshotted first. Shared between the Lean emitter and
/// `cambrian-predict` so the two cannot drift; the EVM backend applies the
/// same semantics through its IR path (`solidity/evm/route.rs`,
/// `gen_updates_with_snapshots_from_phase_ir`).
pub struct PrecommitSnapshot {
    /// The read as written in the source (`m_total`, `m_shares[msg::sender]`).
    pub read: Expr,
    /// The `_pre_<member>_<i>` local the read is captured into.
    pub local: String,
}

/// The pre-commit snapshots of `actions`: reads of `committed` members inside
/// *outbound* actions only (send / var-call / deploy / effect / call /
/// updateCode). A scalar member is captured whole; a mapping only where it is
/// indexed. Discovery order (first occurrence) names the locals.
pub fn precommit_snapshots(
    entity: &Entity,
    committed: &std::collections::HashSet<String>,
    actions: &[RouteAction],
) -> Vec<PrecommitSnapshot> {
    let outbound: std::cell::RefCell<Vec<Expr>> = std::cell::RefCell::new(Vec::new());
    for action in actions {
        map_action_exprs(action, &|owner, e| {
            if action_leaves_contract(owner) {
                outbound.borrow_mut().push(e.clone());
            }
            e.clone()
        });
    }
    committed_reads_in(entity, committed, &outbound.into_inner())
        .into_iter()
        .enumerate()
        .map(|(i, read)| {
            let member = match &read.kind {
                ExprKind::Index(base, _) => match &base.as_ref().kind {
                    ExprKind::Ident(n) => n.clone(),
                    _ => unreachable!("only ident-based indexes are recorded"),
                },
                ExprKind::Ident(n) => n.clone(),
                _ => unreachable!("only idents and indexes are recorded"),
            };
            PrecommitSnapshot {
                read,
                local: format!("_pre_{}_{}", member, i),
            }
        })
        .collect()
}

/// `actions` with every snapshotted read inside an outbound action replaced
/// by its `_pre_*` local. Non-outbound positions (returns, `if` conditions,
/// `let` values) are left reading the committed state, mirroring the EVM
/// backend.
pub fn rewrite_actions_precommit(
    actions: &[RouteAction],
    snapshots: &[PrecommitSnapshot],
) -> Vec<RouteAction> {
    use solidity::core::types::subst_expr_where;
    if snapshots.is_empty() {
        return actions.to_vec();
    }
    actions
        .iter()
        .map(|a| {
            map_action_exprs(a, &|owner, e| {
                if !action_leaves_contract(owner) {
                    return e.clone();
                }
                subst_expr_where(e, &|inner| {
                    snapshots
                        .iter()
                        .find(|s| &s.read == inner)
                        .map(|s| Expr::new(ExprKind::Ident(s.local.clone())))
                })
            })
        })
        .collect()
}

/// Apply `f` to every expression an action holds, rebuilding the action.
/// Recurses into the nested action lists (`if`, `for`, `rescue`).
///
/// `f` receives the owning action alongside the expression so a caller
/// can scope its rewrite to particular kinds of action.
fn map_action_exprs(
    action: &RouteAction,
    f: &dyn Fn(&RouteAction, &Expr) -> Expr,
) -> RouteAction {
    let m = |e: &Expr| f(action, e);
    let ms = |es: &Vec<Expr>| es.iter().map(|e| f(action, e)).collect::<Vec<_>>();
    let mas = |as_: &Vec<RouteAction>| {
        as_.iter()
            .map(|a| map_action_exprs(a, f))
            .collect::<Vec<_>>()
    };
    match action {
        RouteAction::Send {
            message,
            args,
            dest,
            send_options,
        } => RouteAction::Send {
            message: message.clone(),
            args: ms(args),
            dest: m(dest),
            send_options: send_options.as_ref().map(&m),
        },
        RouteAction::Conditional {
            condition,
            then_actions,
            else_actions,
        } => RouteAction::Conditional {
            condition: m(condition),
            then_actions: mas(then_actions),
            else_actions: mas(else_actions),
        },
        RouteAction::Return { values } => RouteAction::Return { values: ms(values) },
        RouteAction::Let { pattern, value } => RouteAction::Let {
            pattern: pattern.clone(),
            value: m(value),
        },
        RouteAction::Effect {
            namespace,
            name,
            args,
        } => RouteAction::Effect {
            namespace: namespace.clone(),
            name: name.clone(),
            args: ms(args),
        },
        RouteAction::Deploy {
            entity,
            send_options,
            constructor_args,
        } => RouteAction::Deploy {
            entity: entity.clone(),
            send_options: send_options.as_ref().map(&m),
            constructor_args: ms(constructor_args),
        },
        RouteAction::Rescue { tag, action } => RouteAction::Rescue {
            tag: tag.clone(),
            action: Box::new(map_action_exprs(action, f)),
        },
        RouteAction::OnRevert { action, throw } => RouteAction::OnRevert {
            action: Box::new(map_action_exprs(action, f)),
            throw: Box::new(map_action_exprs(throw, f)),
        },
        RouteAction::Throw { error_code } => RouteAction::Throw {
            error_code: *error_code,
        },
        RouteAction::ThrowCustom { name, args } => RouteAction::ThrowCustom {
            name: name.clone(),
            args: ms(args),
        },
        RouteAction::Emit { event_name, args } => RouteAction::Emit {
            event_name: event_name.clone(),
            args: ms(args),
        },
        RouteAction::CallRoute { name, args } => RouteAction::CallRoute {
            name: name.clone(),
            args: ms(args),
        },
        RouteAction::VarCall {
            name,
            message,
            args,
            dest,
            send_options,
        } => RouteAction::VarCall {
            name: name.clone(),
            message: message.clone(),
            args: ms(args),
            dest: m(dest),
            send_options: send_options.as_ref().map(&m),
        },
        RouteAction::UpdateCode {
            update_args,
            callback_route,
            callback_args,
        } => RouteAction::UpdateCode {
            update_args: ms(update_args),
            callback_route: callback_route.clone(),
            callback_args: ms(callback_args),
        },
        RouteAction::For {
            pattern,
            iter,
            body,
        } => RouteAction::For {
            pattern: pattern.clone(),
            iter: m(iter),
            body: mas(body),
        },
    }
}

/// Does this action leave the contract?
///
/// Only outbound actions get their member reads snapshotted. The
/// distinction matters: `return(m_result)` is the route's *output* and
/// has always reported the value the route just committed — a route
/// that computes a member and hands it back would otherwise return the
/// pre-call value. Emitted events read the same way. What genuinely
/// needs the pre-commit view is the argument to a call the contract
/// makes to someone else, because on EVM those are ordered after the
/// storage writes to keep checks-effects-interactions.
fn action_leaves_contract(action: &RouteAction) -> bool {
    matches!(
        action,
        RouteAction::Send { .. }
            | RouteAction::VarCall { .. }
            | RouteAction::Deploy { .. }
            | RouteAction::Effect { .. }
            | RouteAction::CallRoute { .. }
            | RouteAction::UpdateCode { .. }
    )
}

/// Reads of `committed` members anywhere in `exprs`.
///
/// A scalar is captured whole; a mapping only where it is indexed
/// (`m_balances[k]`) — the mapping itself is not a value on EVM.
fn committed_reads_in(
    entity: &Entity,
    committed: &std::collections::HashSet<String>,
    exprs: &[Expr],
) -> Vec<Expr> {
    let found: std::cell::RefCell<Vec<Expr>> = std::cell::RefCell::new(Vec::new());
    let note = |e: &Expr| {
        let mut f = found.borrow_mut();
        if !f.contains(e) {
            f.push(e.clone());
        }
    };

    let is_committed_member = |name: &str| -> Option<&Member> {
        if !committed.contains(name) {
            return None;
        }
        entity.members.iter().find(|m| m.name == name)
    };

    for e in exprs {
        // `subst_expr_where` short-circuits on a match, so this pass only
        // records and never rewrites, keeping the walk going.
        solidity::core::types::subst_expr_where(e, &|inner| {
            match &inner.kind {
                ExprKind::Index(base, _) => {
                    if let ExprKind::Ident(name) = &base.as_ref().kind {
                        if let Some(member) = is_committed_member(name) {
                            if solidity::core::types::is_mapping_type(&member.ty) {
                                note(inner);
                            }
                        }
                    }
                }
                ExprKind::Ident(name) => {
                    if let Some(member) = is_committed_member(name) {
                        if !solidity::core::types::is_mapping_type(&member.ty) && !solidity::core::types::is_vec_type(&member.ty) {
                            note(inner);
                        }
                    }
                }
                _ => {}
            }
            None
        });
    }

    found.into_inner()
}

/// Reorder a list of resolved transforms according to temporal dependency
/// ordering. Members not present in the temporal order are placed at the end.
pub fn order_transforms_temporally<'a>(
    mut transforms: Vec<ResolvedTransform<'a>>,
    temporal_orders: &[crate::validate::TemporalOrder],
    route_name: &str,
) -> Vec<ResolvedTransform<'a>> {
    if let Some(ord) = temporal_orders.iter().find(|o| o.route_name == route_name) {
        transforms.sort_by_key(|rt| {
            ord.order.iter().position(|n| n == &rt.member.name).unwrap_or(usize::MAX)
        });
    }
    transforms
}

pub fn dispatch_action(
    emitter: &dyn ActionEmitter,
    action: &RouteAction,
    entity: &Entity,
    route: &Route,
    program: &Program,
    indent: &str,
) -> String {
    match action {
        RouteAction::Let { pattern, value } => {
            emitter.emit_let(pattern, value, entity, route, program, indent)
        }
        RouteAction::Return { values } => {
            emitter.emit_return(values, entity, route, program, indent)
        }
        RouteAction::Throw { error_code } => {
            emitter.emit_throw(*error_code, indent)
        }
        RouteAction::ThrowCustom { name, args } => {
            emitter.emit_throw_custom(name, args, entity, route, program, indent)
        }
        RouteAction::Send { message, args, dest, send_options } => {
            emitter.emit_send(message, args, dest, send_options.as_ref(), entity, route, program, indent)
        }
        RouteAction::Deploy { entity: target_entity, send_options, constructor_args } => {
            emitter.emit_deploy(target_entity, send_options.as_ref(), constructor_args, entity, route, program, indent)
        }
        RouteAction::Conditional { condition, then_actions, else_actions } => {
            let inner_indent = format!("{}    ", indent);
            let then_code: String = then_actions.iter()
                .map(|a| dispatch_action(emitter, a, entity, route, program, &inner_indent))
                .collect();
            let else_code: String = else_actions.iter()
                .map(|a| dispatch_action(emitter, a, entity, route, program, &inner_indent))
                .collect();
            emitter.format_conditional(condition, &then_code, &else_code, entity, route, indent)
        }
        RouteAction::OnRevert { .. } => panic!(
            "`on revert` reached a legacy route printer: validation (E27) admits it only on the EVM domain in checker-owned routes"
        ),
        RouteAction::Rescue { tag, action: inner } => {
            let inner_indent = format!("{}    ", indent);
            let inner_code = dispatch_action(emitter, inner, entity, route, program, &inner_indent);
            emitter.format_rescue(tag, &inner_code, inner, entity, route, program, indent)
        }
        RouteAction::CallRoute { name, args } => {
            emitter.emit_call_route(name, args, entity, route, indent)
        }
        RouteAction::Effect { namespace, name, args } => {
            emitter.emit_effect(namespace, name, args, entity, route, indent)
        }
        RouteAction::VarCall { name, message, args, dest, send_options } => {
            emitter.emit_var_call(name, message, args, dest, send_options.as_ref(), entity, route, program, indent)
        }
        RouteAction::UpdateCode { update_args, callback_route, callback_args } => {
            emitter.emit_update_code(update_args, callback_route, callback_args, entity, route, program, indent)
        }
        RouteAction::For { pattern, iter, body } => {
            let inner_indent = format!("{}    ", indent);
            let body_code: String = body.iter()
                .map(|a| dispatch_action(emitter, a, entity, route, program, &inner_indent))
                .collect();
            emitter.format_for(pattern, iter, &body_code, entity, route, indent)
        }
        RouteAction::Emit { event_name, args } => {
            emitter.emit_emit(event_name, args, entity, route, program, indent)
        }
    }
}
