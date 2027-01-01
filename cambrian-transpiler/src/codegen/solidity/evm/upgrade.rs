// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! Upgradeable entities (SL-24): an entity listed in `evm.uups_entities`
//! (attested policy) or `evm.erc1822_entities` (ERC-1822 policy) is deployed
//! behind `__CamProxy_<E>`, an ERC-1967 proxy with no admin and no selectors
//! of its own. Proxy storage holds the state; the implementation holds the
//! code. Who may upgrade is the author's route guard; the compiler adds only
//! integrity checks. Validation (F9 / E32 / L21, `validate/upgrades.rs`)
//! accepts every configuration this module sees.

use crate::ast::{Entity, Program, Type};
use crate::codegen::solidity::core::ctx::EvmCtx;
use crate::codegen::solidity::core::types::sol_type_entity;
use crate::codegen::storage_layout::{compute_layout_upgradeable, SlotKind, TypeScope};
use crate::project::UpgradePolicy;

/// The ERC-1967 implementation slot, `bytes32(uint256(keccak256("eip1967.proxy.implementation")) - 1)`.
pub(crate) const IMPLEMENTATION_SLOT: &str =
    "0x360894a13ba1a3210667c828492db98dca3e2076cc3735a920a3ca505d382bbc";

pub(crate) fn proxy_name(entity: &str) -> String {
    format!("__CamProxy_{entity}")
}

/// Whether `route` contains an upgrade action (it gets the proxy guard).
pub(super) fn route_upgrades(route: &crate::ast::Route) -> bool {
    fn walk(actions: &[crate::ast::RouteAction]) -> bool {
        actions.iter().any(|a| match a {
            crate::ast::RouteAction::Effect { namespace, name, .. } => {
                crate::validate::is_upgrade_action(namespace, name)
            }
            crate::ast::RouteAction::Conditional { then_actions, else_actions, .. } => {
                walk(then_actions) || walk(else_actions)
            }
            crate::ast::RouteAction::For { body, .. } => walk(body),
            _ => false,
        })
    }
    route.body.all_actions().into_iter().any(|a| walk(std::slice::from_ref(a)))
}

/// File-scope declarations shared by every proxy and implementation.
pub(super) fn gen_header(ctx: &EvmCtx) -> String {
    if ctx.upgrades.is_empty() {
        return String::new();
    }
    let attested = ctx.upgrades.policies.values().any(|p| *p == UpgradePolicy::Attested);
    let mut out = String::from(
        "interface I__CamUpgradeable {\n\
         \x20   error UpgradeOnlyFactory();\n\
         \x20   error UpgradeMissingImplementation();\n\
         \x20   error UpgradeNotProxy();\n\
         \x20   error UpgradeDelegatedUUID();\n\
         \x20   error UpgradeIdentityBound();\n\
         \x20   error UpgradeInvalidTarget(address target);\n\
         \x20   error UpgradeUnsupportedUUID(bytes32 uuid);\n\
         \x20   event Upgraded(address indexed implementation);\n\
         \x20   function proxiableUUID() external view returns (bytes32);\n",
    );
    if attested {
        out.push_str(
            "    error UpgradeNotInitialized();\n\
             \x20   error UpgradeCodeHashMismatch(bytes32 expected, bytes32 actual);\n\
             \x20   error UpgradeIncompatibleStorage(bytes32 expected, bytes32 actual);\n\
             \x20   function camStorageSchema() external view returns (bytes32);\n",
        );
    }
    if ctx.upgrades.policies.values().any(|p| *p == UpgradePolicy::Erc1822) {
        out.push_str(
            "    error UpgradeCallFailed();\n\
             \x20   error UpgradeNonPayable();\n",
        );
    }
    out.push_str("}\n\n");
    out
}

fn identity_params(entity: &Entity, ctx: &EvmCtx) -> Vec<(String, String)> {
    entity
        .members
        .iter()
        .filter(|m| m.is_identity)
        .map(|m| (sol_type_entity(entity, &m.ty, true, ctx), m.name.clone()))
        .collect()
}

/// `__CamProxy_<E>`: the CREATE2 subject the factory deploys. Its constructor
/// installs the factory's initial implementation and binds the identity in
/// proxy storage; every call is delegated.
pub(super) fn gen_proxy(entity: &Entity, ctx: &EvmCtx) -> String {
    let ids = identity_params(entity, ctx);
    let mut params = vec!["address factory_".to_string()];
    params.extend(ids.iter().map(|(t, n)| format!("{t} {n}_")));
    let mut args = vec!["factory_".to_string()];
    args.extend(ids.iter().map(|(_, n)| format!("{n}_")));
    format!(
        "contract {proxy} {{\n\
         \x20   bytes32 private constant _CAM_IMPLEMENTATION_SLOT = {slot};\n\n\
         \x20   constructor({params}) {{\n\
         \x20       if (msg.sender != factory_) revert I__CamUpgradeable.UpgradeOnlyFactory();\n\
         \x20       address implementation = ICambrianFactory(factory_).initialImplementation(keccak256(\"{e}\"));\n\
         \x20       if (implementation.code.length == 0) revert I__CamUpgradeable.UpgradeMissingImplementation();\n\
         \x20       assembly (\"memory-safe\") {{ sstore(_CAM_IMPLEMENTATION_SLOT, implementation) }}\n\
         \x20       emit I__CamUpgradeable.Upgraded(implementation);\n\
         \x20       (bool ok, bytes memory ret) = implementation.delegatecall(abi.encodeCall({e}.__cam_bindIdentity, ({args})));\n\
         \x20       if (!ok) {{\n\
         \x20           assembly (\"memory-safe\") {{ revert(add(ret, 32), mload(ret)) }}\n\
         \x20       }}\n\
         \x20   }}\n\n\
         \x20   fallback() external payable {{\n\
         \x20       assembly {{\n\
         \x20           let implementation := sload(_CAM_IMPLEMENTATION_SLOT)\n\
         \x20           calldatacopy(0, 0, calldatasize())\n\
         \x20           let ok := delegatecall(gas(), implementation, 0, calldatasize(), 0, 0)\n\
         \x20           returndatacopy(0, 0, returndatasize())\n\
         \x20           switch ok\n\
         \x20           case 0 {{ revert(0, returndatasize()) }}\n\
         \x20           default {{ return(0, returndatasize()) }}\n\
         \x20       }}\n\
         \x20   }}\n\
         }}\n\n",
        proxy = proxy_name(&entity.name),
        slot = IMPLEMENTATION_SLOT,
        params = params.join(", "),
        e = entity.name,
        args = args.join(", "),
    )
}

/// The implementation constructor: it locks the implementation's own storage
/// (`_initialized`, so its bootstrap can never run there) and writes the
/// `evm.implementation_initial_state` values, which proxies never see.
pub(super) fn gen_implementation_constructor(entity: &Entity, ctx: &EvmCtx) -> String {
    let mut out = String::from("    constructor() {\n        _initialized = true;\n");
    for v in ctx.upgrades.initial_state.iter().filter(|v| v.entity == entity.name) {
        out.push_str(&format!("        {} = {};\n", v.member, v.value));
        if let Some(event) = &v.emit {
            out.push_str(&format!("        emit {event}({});\n", v.value));
        }
    }
    out.push_str("    }\n");
    out
}

/// Proxy-context checks, identity binding, and the policy's upgrade helper.
pub(super) fn gen_support(entity: &Entity, program: &Program, ctx: &EvmCtx, policy: UpgradePolicy) -> String {
    let mut out = format!(
        "    address private immutable _cam_self = address(this);\n\
         \x20   bytes32 private constant _CAM_IMPLEMENTATION_SLOT = {IMPLEMENTATION_SLOT};\n\n\
         \x20   function proxiableUUID() external view returns (bytes32) {{\n\
         \x20       if (address(this) != _cam_self) revert I__CamUpgradeable.UpgradeDelegatedUUID();\n\
         \x20       return _CAM_IMPLEMENTATION_SLOT;\n\
         \x20   }}\n\n\
         \x20   function _cam_requireProxy() internal view {{\n\
         \x20       address implementation;\n\
         \x20       assembly (\"memory-safe\") {{ implementation := sload(_CAM_IMPLEMENTATION_SLOT) }}\n\
         \x20       if (address(this) == _cam_self || implementation != _cam_self) revert I__CamUpgradeable.UpgradeNotProxy();\n\
         \x20   }}\n\n"
    );
    let ids = identity_params(entity, ctx);
    let mut params = vec!["address factory_".to_string()];
    params.extend(ids.iter().map(|(t, n)| format!("{t} {n}_")));
    out.push_str(&format!(
        "    function __cam_bindIdentity({}) external {{\n\
         \x20       _cam_requireProxy();\n\
         \x20       if (_factory != address(0) || _initialized || msg.sender != factory_ || factory_ == address(0)) revert I__CamUpgradeable.UpgradeIdentityBound();\n\
         \x20       _factory = factory_;\n",
        params.join(", ")
    ));
    for (_, n) in &ids {
        out.push_str(&format!("        {n} = {n}_;\n"));
    }
    out.push_str("    }\n\n");
    match policy {
        UpgradePolicy::Attested => {
            out.push_str(&format!(
                "    bytes32 private constant _CAM_STORAGE_SCHEMA = keccak256(bytes(\"{}\"));\n\n\
                 \x20   function camStorageSchema() external pure returns (bytes32) {{\n\
                 \x20       return _CAM_STORAGE_SCHEMA;\n\
                 \x20   }}\n\n",
                storage_schema(entity, program)
            ));
            out.push_str(ATTESTED_UPGRADE);
        }
        UpgradePolicy::Erc1822 => out.push_str(ERC1822_UPGRADE),
    }
    out
}

/// `evm::upgradeTo(target, expectedCodeHash)`: the target's code hash, its
/// ERC-1822 UUID and its storage-layout fingerprint must all match.
const ATTESTED_UPGRADE: &str = r#"    function _cam_upgradeTo(address target, bytes32 expectedCodeHash) internal {
        _cam_requireProxy();
        if (!_initialized) revert I__CamUpgradeable.UpgradeNotInitialized();
        if (target.code.length == 0) revert I__CamUpgradeable.UpgradeInvalidTarget(target);
        if (target.codehash != expectedCodeHash) {
            revert I__CamUpgradeable.UpgradeCodeHashMismatch(expectedCodeHash, target.codehash);
        }
        try I__CamUpgradeable(target).proxiableUUID() returns (bytes32 uuid) {
            if (uuid != _CAM_IMPLEMENTATION_SLOT) revert I__CamUpgradeable.UpgradeUnsupportedUUID(uuid);
        } catch {
            revert I__CamUpgradeable.UpgradeInvalidTarget(target);
        }
        bytes32 schema;
        try I__CamUpgradeable(target).camStorageSchema() returns (bytes32 s) {
            schema = s;
        } catch {
            revert I__CamUpgradeable.UpgradeInvalidTarget(target);
        }
        if (schema != _CAM_STORAGE_SCHEMA) {
            revert I__CamUpgradeable.UpgradeIncompatibleStorage(_CAM_STORAGE_SCHEMA, schema);
        }
        assembly ("memory-safe") { sstore(_CAM_IMPLEMENTATION_SLOT, target) }
        emit I__CamUpgradeable.Upgraded(target);
    }

"#;

/// `evm::upgradeToAndCall(target, data)`: the ERC-1822 upgrade (as in
/// OpenZeppelin `UUPSUpgradeable`), then `data` delegated to the new code.
const ERC1822_UPGRADE: &str = r#"    function _cam_upgradeToAndCall(address target, bytes memory data) internal {
        _cam_requireProxy();
        if (target.code.length == 0) revert I__CamUpgradeable.UpgradeInvalidTarget(target);
        try I__CamUpgradeable(target).proxiableUUID() returns (bytes32 uuid) {
            if (uuid != _CAM_IMPLEMENTATION_SLOT) revert I__CamUpgradeable.UpgradeUnsupportedUUID(uuid);
        } catch {
            revert I__CamUpgradeable.UpgradeInvalidTarget(target);
        }
        assembly ("memory-safe") { sstore(_CAM_IMPLEMENTATION_SLOT, target) }
        emit I__CamUpgradeable.Upgraded(target);
        if (data.length > 0) {
            (bool ok, bytes memory ret) = target.delegatecall(data);
            if (!ok) {
                if (ret.length == 0) revert I__CamUpgradeable.UpgradeCallFailed();
                assembly ("memory-safe") { revert(add(ret, 32), mload(ret)) }
            }
        } else if (msg.value > 0) {
            revert I__CamUpgradeable.UpgradeNonPayable();
        }
    }

"#;

/// The storage-layout fingerprint of an attested entity (owner ruling c):
/// every storage variable's slot, offset, size, kind, name and type, then the
/// shapes of the records and enums those types reach. Events, errors,
/// constants and printing do not enter it. Two implementations upgrade into
/// each other only when their fingerprints are equal.
pub(crate) fn storage_schema(entity: &Entity, program: &Program) -> String {
    let layout = compute_layout_upgradeable(entity, program);
    let mut out = String::from("cambrian-storage-layout-v1");
    let mut nominal = std::collections::BTreeMap::new();
    let scope = TypeScope { own: Some(entity), records: &program.records, enums: &program.enums };
    for s in &layout.slots {
        let kind = match s.kind {
            SlotKind::Value => "value",
            SlotKind::Mapping => "mapping",
            SlotKind::DynamicArray => "array",
            SlotKind::Struct => "struct",
        };
        let ty = s.ty.as_ref().map(crate::pretty::fmt_type).unwrap_or_else(|| "-".into());
        out.push_str(&format!(";{}:{}:{}:{}:{}:{}", s.slot, s.offset, s.size, kind, s.name, ty));
        if let Some(t) = &s.ty {
            reach(entity, scope, t, &mut nominal);
        }
    }
    for shape in nominal.values() {
        out.push_str(&format!(";{shape}"));
    }
    out
}

/// Collect the record and enum shapes `ty` reaches, by name; a program type
/// that one of `entity`'s own hides is `program.Name`.
fn reach(entity: &Entity, scope: TypeScope, ty: &Type, seen: &mut std::collections::BTreeMap<String, String>) {
    let fmt = crate::pretty::fmt_type;
    match ty {
        Type::Simple(name) => {
            let own = entity.records.iter().any(|r| r.name == *name) || entity.enums.iter().any(|e| e.name == *name);
            let label = if scope.own.is_none() && own { format!("program.{name}") } else { name.clone() };
            if seen.contains_key(&label) {
                return;
            }
            if let Some((r, scope)) = scope.record(ty) {
                let fields: Vec<String> = r.fields.iter().map(|f| format!("{}:{}", f.name, fmt(&f.ty))).collect();
                seen.insert(label.clone(), format!("record {label}{{{}}}", fields.join(",")));
                for f in &r.fields {
                    reach(entity, scope, &f.ty, seen);
                }
            } else if let Some((e, scope)) = scope.enumeration(ty) {
                let variants: Vec<String> = e
                    .variants
                    .iter()
                    .map(|v| format!("{}({})", v.name, v.fields.iter().map(fmt).collect::<Vec<_>>().join(",")))
                    .collect();
                seen.insert(label.clone(), format!("enum {label}{{{}}}", variants.join(",")));
                for v in &e.variants {
                    for f in &v.fields {
                        reach(entity, scope, f, seen);
                    }
                }
            }
        }
        Type::Generic(_, params) | Type::Tuple(params) => {
            for p in params {
                reach(entity, scope, p, seen);
            }
        }
        Type::TypedAddress(_) => {}
    }
}
