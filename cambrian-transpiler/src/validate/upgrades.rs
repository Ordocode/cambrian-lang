// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! Upgradeable entities (EVM, SL-24): the `evm.uups_entities` /
//! `evm.erc1822_entities` / `evm.implementation_initial_state` settings (F9)
//! and the `evm::upgradeTo` / `evm::upgradeToAndCall` route actions (E32 on
//! EVM, L21 on Lean). Codegen assumes a configuration these rules accept.

use super::Diagnostic;
use crate::ast::{Entity, Program, Route, RouteAction, Type};
use crate::project::{ProjectConfig, UpgradePlan, UpgradePolicy};
use crate::target::Target;

/// The two upgrade actions, by name.
pub fn is_upgrade_action(namespace: &str, name: &str) -> bool {
    namespace == "evm" && matches!(name, "upgradeTo" | "upgradeToAndCall")
}

/// Every diagnostic for upgradeable entities. `config` is `None` in
/// single-file mode, where no entity can opt in.
pub fn validate_upgrades(config: Option<&ProjectConfig>, program: &Program, target: Target) -> Vec<Diagnostic> {
    let mut diags = Vec::new();
    match target {
        Target::Evm => {
            let evm = config.map(|c| c.resolved_evm()).unwrap_or_default();
            let plan = evm.upgrade_plan();
            check_config(&evm, &plan, program, &mut diags);
            for entity in &program.entities {
                check_entity(entity, plan.policy(&entity.name), &mut diags);
            }
        }
        Target::Lean => {
            for (entity, route, name) in upgrade_actions(program) {
                diags.push(Diagnostic::error(
                    "L21",
                    format!(
                        "`{entity}::{route}`: `evm::{name}` has no Lean lowering; the Lean model has one code version"
                    ),
                ));
            }
        }
        _ => {
            for (entity, route, name) in upgrade_actions(program) {
                diags.push(Diagnostic::error(
                    "E32",
                    format!("`{entity}::{route}`: `evm::{name}` is available on target evm only"),
                ));
            }
        }
    }
    diags
}

fn upgrade_actions(program: &Program) -> Vec<(String, String, String)> {
    let mut out = Vec::new();
    for entity in &program.entities {
        for route in &entity.routes {
            walk_actions(&route.body.all_actions(), &mut |namespace, name, _| {
                if is_upgrade_action(namespace, name) {
                    out.push((entity.name.clone(), route.name.clone(), name.to_string()));
                }
            });
        }
    }
    out
}

fn walk_actions(actions: &[&RouteAction], f: &mut dyn FnMut(&str, &str, usize)) {
    for a in actions {
        match a {
            RouteAction::Effect { namespace, name, args } => f(namespace, name, args.len()),
            RouteAction::Conditional { then_actions, else_actions, .. } => {
                walk_actions(&then_actions.iter().collect::<Vec<_>>(), f);
                walk_actions(&else_actions.iter().collect::<Vec<_>>(), f);
            }
            RouteAction::For { body, .. } => walk_actions(&body.iter().collect::<Vec<_>>(), f),
            _ => {}
        }
    }
}

fn f9(diags: &mut Vec<Diagnostic>, message: String) {
    diags.push(Diagnostic::error("F9", message));
}

fn e32(diags: &mut Vec<Diagnostic>, message: String) {
    diags.push(Diagnostic::error("E32", message));
}

fn check_config(
    evm: &crate::project::EvmConfig,
    plan: &UpgradePlan,
    program: &Program,
    diags: &mut Vec<Diagnostic>,
) {
    let mut seen = std::collections::HashSet::new();
    for (key, list) in [("uups_entities", &evm.uups_entities), ("erc1822_entities", &evm.erc1822_entities)] {
        for name in list {
            if !seen.insert(name.as_str()) {
                f9(diags, format!("evm.{key}: `{name}` is listed more than once in `evm.uups_entities` / `evm.erc1822_entities`"));
            }
            if !program.entities.iter().any(|e| e.name == *name) {
                f9(diags, format!("evm.{key}: `{name}` is not an entity of the program"));
            }
        }
    }
    if !plan.is_empty() && evm.allow_constructor_payable() {
        f9(
            diags,
            "evm.uups_entities / evm.erc1822_entities need `evm.allow_constructor_payable: false` (a proxy is deployed without value)"
                .to_string(),
        );
    }
    let mut members = std::collections::HashSet::new();
    for v in &evm.implementation_initial_state {
        let at = format!("evm.implementation_initial_state: `{}.{}`", v.entity, v.member);
        let Some(entity) = program.entities.iter().find(|e| e.name == v.entity) else {
            f9(diags, format!("{at}: `{}` is not an entity of the program", v.entity));
            continue;
        };
        if plan.policy(&v.entity).is_none() {
            f9(diags, format!("{at}: `{}` is not listed in `evm.uups_entities` or `evm.erc1822_entities`", v.entity));
        }
        if !members.insert((v.entity.as_str(), v.member.as_str())) {
            f9(diags, format!("{at} is set more than once"));
        }
        let Some(member) = entity.members.iter().find(|m| m.name == v.member) else {
            f9(diags, format!("{at}: `{}` has no member `{}`", v.entity, v.member));
            continue;
        };
        if member.is_identity {
            f9(diags, format!("{at}: an identity member is bound per proxy, not per implementation"));
            continue;
        }
        let ty = resolve_alias(program, &member.ty);
        let Some(bits) = unsigned_bits(&ty) else {
            f9(diags, format!("{at}: the member must be an unsigned integer, found `{}`", crate::pretty::fmt_type(&member.ty)));
            continue;
        };
        if bits < 64 && v.value >> bits != 0 {
            f9(diags, format!("{at}: {} does not fit in {bits} bits", v.value));
        }
        if let Some(event) = &v.emit {
            let decl = entity.events.iter().chain(&program.events).find(|e| e.name == *event);
            match decl {
                None => f9(diags, format!("{at}: no event `{event}` in `{}` or the program", v.entity)),
                Some(d) if d.params.len() != 1 || resolve_alias(program, &d.params[0].ty) != ty => f9(
                    diags,
                    format!("{at}: event `{event}` must take exactly one parameter of the member's type"),
                ),
                Some(_) => {}
            }
        }
    }
}

fn resolve_alias(program: &Program, ty: &Type) -> Type {
    let mut ty = ty.clone();
    for _ in 0..16 {
        let Type::Simple(name) = &ty else { break };
        match program.type_aliases.iter().find(|a| a.name == *name) {
            Some(a) => ty = a.ty.clone(),
            None => break,
        }
    }
    ty
}

fn unsigned_bits(ty: &Type) -> Option<u32> {
    let Type::Simple(name) = ty else { return None };
    match name.as_str() {
        "u8" => Some(8),
        "u16" => Some(16),
        "u32" => Some(32),
        "u64" => Some(64),
        "u128" => Some(128),
        "U256" | "uint256" => Some(256),
        _ => None,
    }
}

/// An identity member is passed to the proxy constructor and bound by a
/// delegatecall, so it must be one static ABI word.
fn static_word(ty: &Type) -> bool {
    match ty {
        Type::TypedAddress(_) => true,
        Type::Simple(name) => matches!(
            name.as_str(),
            "bool" | "address" | "pubkey" | "usize" | "u8" | "u16" | "u32" | "u64" | "u128" | "U256" | "uint256"
                | "i8" | "i16" | "i32" | "i64" | "i128"
        ),
        _ => false,
    }
}

/// Route names an upgradeable entity's proxy or bootstrap declares. Names
/// every EVM contract declares (`_factory`, `_initialized`, `_cam*`) are E33.
fn reserved_route(name: &str, policy: UpgradePolicy) -> bool {
    name == "proxiableUUID" || (policy == UpgradePolicy::Attested && matches!(name, "initialize" | "camStorageSchema"))
}

fn route_can_upgrade(route: &Route) -> bool {
    !route.is_view && !route.is_pure && !crate::ast::is_init_route(route) && route.name != "constructor"
}

fn check_entity(entity: &Entity, policy: Option<UpgradePolicy>, diags: &mut Vec<Diagnostic>) {
    let e = &entity.name;
    if let Some(policy) = policy {
        for m in &entity.members {
            if m.is_identity && !static_word(&m.ty) {
                e32(
                    diags,
                    format!(
                        "`{e}.{}`: an identity member of an upgradeable entity must be one static ABI word (an integer, `bool` or an address), found `{}`",
                        m.name,
                        crate::pretty::fmt_type(&m.ty)
                    ),
                );
            }
        }
        for r in &entity.routes {
            if reserved_route(&r.name, policy) {
                e32(diags, format!("`{e}::{}`: this route name is reserved in an upgradeable entity", r.name));
            }
        }
    }
    for route in &entity.routes {
        let mut found = Vec::new();
        walk_actions(&route.body.all_actions(), &mut |namespace, name, arity| {
            if is_upgrade_action(namespace, name) {
                found.push((name.to_string(), arity));
            }
        });
        let at = format!("`{e}::{}`", route.name);
        for (name, arity) in found {
            if arity != 2 {
                e32(diags, format!("{at}: `evm::{name}` takes 2 arguments, found {arity}"));
            }
            match policy {
                None => e32(
                    diags,
                    format!(
                        "{at}: `evm::{name}` needs `{e}` in `evm.{}` (project mode)",
                        if name == "upgradeTo" { "uups_entities" } else { "erc1822_entities" }
                    ),
                ),
                Some(p) if p.action() != name => e32(
                    diags,
                    format!(
                        "{at}: `evm::{name}` is not the upgrade action of `{e}`'s policy; it upgrades with `evm::{}`",
                        p.action()
                    ),
                ),
                Some(_) => {}
            }
            if !route_can_upgrade(route) {
                e32(diags, format!("{at}: `evm::{name}` runs only in a state-changing route (not a view, pure or constructor route)"));
            }
        }
    }
}
