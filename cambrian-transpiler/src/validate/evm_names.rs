// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! E33: source names the EVM output already declares.
//!
//! The EVM backend declares its own names next to the program's: the
//! factory and its interface, forge-std in every generated test, the
//! factory link and initialization flag of each entity contract, the
//! companions of map and `Vec` members, and the compiler's `_cam*` helpers.
//! A source declaration with one of those names would make the Solidity
//! fail to compile, so the program is refused instead. Source names that
//! only collide with a compiler helper or with each other after escaping
//! are renamed in codegen instead (`LANGUAGE.md`, "Solidity-reserved name
//! mangling").

use super::Diagnostic;
use crate::ast::{Entity, Program, Type};
use crate::project::{ProjectConfig, UpgradePlan};
use crate::target::Target;

/// The names `import "forge-std/Test.sol"` and `import "forge-std/StdInvariant.sol"`
/// bring into every generated test file, and the `VmSafe` the effect
/// observations import.
const FORGE_STD_NAMES: &[&str] = &[
    "Test", "TestBase", "Vm", "VmSafe", "console", "console2", "safeconsole", "StdAssertions",
    "StdChains", "StdCheats", "StdConstants", "stdError", "StdInvariant", "stdJson", "stdMath",
    "StdStorage", "stdStorage", "StdStyle", "stdToml", "StdUtils",
];

/// Types forge-std's `Test` declares in its base contracts (`StdChains`,
/// `StdCheatsSafe`, `StdInvariant`): inside a generated test contract they
/// hide a source type of the same name.
const FORGE_STD_TEST_TYPES: &[&str] = &[
    "ChainData", "Chain", "RawTx1559", "RawTx1559Detail", "Tx1559", "Tx1559Detail", "TxLegacy",
    "TxDetailLegacy", "AccessList", "RawReceipt", "Receipt", "EIP1559ScriptArtifact",
    "RawEIP1559ScriptArtifact", "RawReceiptLog", "ReceiptLog", "TxReturn", "Account", "AddressType",
    "FuzzSelector", "FuzzArtifactSelector", "FuzzInterface",
];

/// Every E33 diagnostic for `program` on `target` (none off EVM). `config`
/// is `None` in single-file mode, where no entity is upgradeable.
pub fn validate_evm_names(config: Option<&ProjectConfig>, program: &Program, target: Target) -> Vec<Diagnostic> {
    if target != Target::Evm || !super::entity::check_self_containing_types_solidity(program).is_empty() {
        return Vec::new();
    }
    let plan = config.map(|c| c.resolved_evm().upgrade_plan()).unwrap_or_default();
    let mut diags = Vec::new();
    check_file_scope(program, &mut diags);
    for entity in &program.entities {
        check_entity(entity, &plan, &mut diags);
    }
    check_option_carriers(program, &mut diags);
    diags
}

/// A source record or enum spelled like an `Option` carrier (`Option_T`,
/// `Option_T_Tag`) the output declares in the same Solidity scope, or one an
/// entity's contract names, is E33. An entity record or enum that hides a
/// program type whose `Option` a reached program type needs, while the
/// contract declares its own carrier of that name, is X01: both carriers
/// would be one name in the contract.
fn check_option_carriers(program: &Program, diags: &mut Vec<Diagnostic>) {
    let mut ctx = crate::codegen::solidity::core::ctx::EvmCtx::build(program, true, true);
    ctx.checked_options = crate::codegen::solidity::core::option::CheckedOptions::of_program(program);
    let names = crate::codegen::solidity::core::option::option_carrier_names(program, &ctx);
    let carrier = |name: &str| format!("the `Option` carrier `{name}`");
    let file_types = program
        .records
        .iter()
        .map(|r| ("record", &r.name))
        .chain(program.enums.iter().map(|e| ("enum", &e.name)));
    for (kind, name) in file_types {
        if names.file.iter().any(|n| n == name) {
            e33(diags, format!("{kind} `{name}`: the EVM output already declares `{name}` for {}; rename it", carrier(name)));
        }
    }
    for entity in &program.entities {
        let e = &entity.name;
        let used = names.entity.get(e).map(Vec::as_slice).unwrap_or_default();
        let types = entity
            .records
            .iter()
            .map(|r| ("record", &r.name))
            .chain(entity.enums.iter().map(|x| ("enum", &x.name)));
        for (kind, name) in types {
            if used.iter().any(|n| n == name) {
                e33(
                    diags,
                    format!("{kind} `{e}.{name}`: the EVM contract of `{e}` already uses `{name}` for {}; rename it", carrier(name)),
                );
            }
        }
        for name in names.hidden.get(e).into_iter().flatten() {
            if !name.ends_with("_Tag") && used.iter().any(|n| n == name) && own_carrier(program, &ctx, entity, name) {
                diags.push(Diagnostic::error(
                    "X01",
                    format!(
                        "entity `{e}`: its own record or enum makes `{name}` its own `Option` carrier inside the contract, \
                         but a program type it uses needs the program-scope `{name}`; Solidity cannot name both. \
                         Rename the entity's type"
                    ),
                ));
            }
        }
    }
}

/// Whether `entity` declares the carrier `name` in its contract.
fn own_carrier(program: &Program, ctx: &crate::codegen::solidity::core::ctx::EvmCtx, entity: &Entity, name: &str) -> bool {
    entity.records.iter().map(|r| &r.name).chain(entity.enums.iter().map(|x| &x.name)).any(|t| {
        crate::codegen::solidity::core::option::gen_entity_option_structs_for_named(program, ctx, &entity.name, t)
            .contains(&format!("struct {name} {{"))
    })
}

/// Prefixes of the names the compiler emits in every contract and function
/// (helpers, temporaries, wrappers).
const COMPILER_PREFIXES: [&str; 4] = ["_cam_", "__cam", "_camSelf", "_CAM_"];
const COMPILER_PREFIX_REASON: &str = "the compiler (names starting with `_cam_`, `__cam`, `_camSelf` or `_CAM_`)";

fn e33(diags: &mut Vec<Diagnostic>, message: String) {
    diags.push(Diagnostic::error("E33", message));
}

/// Why the generated Solidity file scope already has `name`, given the
/// program's entities.
fn file_scope_reason(name: &str, entities: &[&str], has_tests: bool) -> Option<String> {
    if matches!(name, "CambrianFactory" | "ICambrianFactory") {
        return Some("the deployment factory".into());
    }
    if name.starts_with("__Cam") {
        return Some("the compiler's proxy and code-page contracts (names starting with `__Cam`)".into());
    }
    if FORGE_STD_NAMES.contains(&name) {
        return Some("forge-std, which every generated test imports".into());
    }
    // Only test contracts inherit them.
    if has_tests && FORGE_STD_TEST_TYPES.contains(&name) {
        return Some("forge-std's `Test`, which every generated test contract inherits".into());
    }
    if let Some(e) = name.strip_prefix('I').filter(|e| entities.contains(e)) {
        return Some(format!("the interface of entity `{e}`"));
    }
    if let Some(e) = name.strip_suffix("Test").filter(|e| entities.contains(e)) {
        return Some(format!("the generated test contract of entity `{e}`"));
    }
    if name.ends_with("_CamHarness") || (name.starts_with("Invariant_") && name.ends_with("_Test")) || name.contains("Handler_") {
        return Some("the generated invariant contracts".into());
    }
    None
}

fn check_file_scope(program: &Program, diags: &mut Vec<Diagnostic>) {
    let entities: Vec<&str> = program.entities.iter().map(|e| e.name.as_str()).collect();
    let has_tests = !program.tests.is_empty()
        || !program.fuzz_tests.is_empty()
        || !program.properties.is_empty()
        || !program.invariants.is_empty();
    let declared = program
        .entities
        .iter()
        .map(|e| ("entity", &e.name))
        .chain(program.extern_entities.iter().map(|e| ("extern entity", &e.name)))
        .chain(program.records.iter().map(|r| ("record", &r.name)))
        .chain(program.enums.iter().map(|e| ("enum", &e.name)))
        .chain(program.type_aliases.iter().map(|t| ("type", &t.name)))
        .chain(program.libraries.iter().map(|l| ("library", &l.name)))
        .chain(program.pure_fns.iter().map(|f| ("pure fn", &f.name)))
        .chain(program.events.iter().map(|e| ("event", &e.name)))
        .chain(program.errors.iter().map(|e| ("error", &e.name)));
    for (kind, name) in declared {
        if let Some(reason) = file_scope_reason(name, &entities, has_tests) {
            e33(diags, format!("{kind} `{name}`: the EVM output already declares `{name}` for {reason}; rename it"));
        }
    }
    // A parameter is a Solidity local: one with a compiler prefix shadows the
    // compiler's helper of that name where the body uses it.
    let fns = program
        .pure_fns
        .iter()
        .map(|f| (String::new(), f))
        .chain(program.libraries.iter().flat_map(|l| l.pure_fns.iter().map(move |f| (format!("{}::", l.name), f))));
    let routes = program
        .entities
        .iter()
        .flat_map(|e| e.routes.iter().map(move |r| (format!("{}.{}", e.name, r.name), &r.params)));
    let params = fns
        .map(|(lib, f)| (format!("pure fn `{lib}{}`", f.name), &f.params))
        .chain(routes.map(|(r, ps)| (format!("route `{r}`"), ps)));
    for (owner, ps) in params {
        for p in ps.iter().filter(|p| COMPILER_PREFIXES.iter().any(|x| p.name.starts_with(x))) {
            e33(diags, format!("parameter `{}` of {owner}: the EVM output already declares `{}` for {COMPILER_PREFIX_REASON}; rename it", p.name, p.name));
        }
    }
}

/// Why the generated contract of `entity` already has `name`.
fn contract_scope_reason(entity: &Entity, name: &str, plan: &UpgradePlan) -> Option<String> {
    match name {
        "_factory" => return Some("its factory address".into()),
        "_initialized" => return Some("its initialization flag".into()),
        "initialize"
            if plan.policy(&entity.name).is_none()
                && entity.routes.iter().any(|r| (r.is_init || r.name == "constructor") && !r.params.is_empty()) =>
        {
            return Some("the function that runs the constructor's arguments after deployment".into())
        }
        _ => {}
    }
    if COMPILER_PREFIXES.iter().any(|p| name.starts_with(p)) {
        return Some(COMPILER_PREFIX_REASON.into());
    }
    for m in &entity.members {
        let base = m.name.as_str();
        match &m.ty {
            Type::Generic(g, _) if g == "HashMap" => {
                for suffix in ["_exists", "_keys", "_keys_index", "_inner_exists"] {
                    if name.strip_prefix(base).is_some_and(|rest| rest == suffix) {
                        return Some(format!("the bookkeeping of map member `{base}`"));
                    }
                }
            }
            Type::Generic(g, _) if g == "Vec" => {
                if name.strip_prefix(base) == Some("Length") {
                    return Some(format!("the length view of `Vec` member `{base}`"));
                }
            }
            _ => {}
        }
    }
    None
}

fn check_entity(entity: &Entity, plan: &UpgradePlan, diags: &mut Vec<Diagnostic>) {
    let e = &entity.name;
    let declared = entity
        .members
        .iter()
        .map(|m| ("member", &m.name))
        .chain(entity.routes.iter().map(|r| ("route", &r.name)))
        .chain(entity.constants.iter().map(|c| ("constant", &c.name)))
        .chain(entity.records.iter().map(|r| ("record", &r.name)))
        .chain(entity.enums.iter().map(|x| ("enum", &x.name)))
        .chain(entity.events.iter().map(|x| ("event", &x.name)))
        .chain(entity.errors.iter().map(|x| ("error", &x.name)));
    for (kind, name) in declared {
        if let Some(reason) = contract_scope_reason(entity, name, plan) {
            e33(diags, format!("{kind} `{e}.{name}`: the EVM contract of `{e}` already declares `{name}` for {reason}; rename it"));
        }
    }
}
