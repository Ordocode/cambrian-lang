// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! Foundry test harness helpers for `CambrianFactory` deploy (BUG-U4 / U4-6 Step 1).
//!
//! Product factory contract codegen lives in `solidity/evm/factory.rs`; this module
//! only emits **calls** into the generated `_{project}_project.sol` factory.

/// Solidity local holding the auto-generated `CambrianFactory` (BUG-U4 U4-4).
pub const CAMBRIAN_FACTORY_VAR: &str = "_cambrianFactory";

pub fn project_sol_file(project_name: &str) -> String {
    format!("_{}_project.sol", project_name)
}

pub fn emit_deterministic_project_import(project_name: &str, out: &mut String) {
    out.push_str(&format!(
        "import \"../src/{}\";\n",
        project_sol_file(project_name)
    ));
}

pub fn emit_cambrian_factory_field(out: &mut String) {
    out.push_str(&format!(
        "    CambrianFactory internal {};\n",
        CAMBRIAN_FACTORY_VAR
    ));
}

pub fn emit_cambrian_factory_new(out: &mut String) {
    out.push_str(&format!(
        "        {} = new CambrianFactory();\n",
        CAMBRIAN_FACTORY_VAR
    ));
}

pub fn factory_deploy_fn_name(entity_name: &str) -> String {
    format!("deploy{}", entity_name)
}

pub fn factory_predict_fn_name(entity_name: &str) -> String {
    format!("predict{}", entity_name)
}

/// `_cambrianFactory.predict{Entity}(identity…)` for forward sibling refs (U4-4c).
pub fn format_factory_predict_call(entity_name: &str, identity_args: &[String]) -> String {
    let fn_name = factory_predict_fn_name(entity_name);
    if identity_args.is_empty() {
        format!("{}.{}()", CAMBRIAN_FACTORY_VAR, fn_name)
    } else {
        format!(
            "{}.{}({})",
            CAMBRIAN_FACTORY_VAR,
            fn_name,
            identity_args.join(", ")
        )
    }
}

/// `assert(address(_inst) == address(_cambrianFactory.predict{Entity}(…)))` after deploy.
pub fn emit_factory_predict_assert(
    entity_name: &str,
    var_name: &str,
    identity_args: &[String],
    out: &mut String,
) {
    let predict = format_factory_predict_call(entity_name, identity_args);
    out.push_str(&format!(
        "        assert(address({}) == address({}));\n",
        var_name, predict
    ));
}

/// `factory.deploy{Entity}(identity…, init…)` cast to the entity type.
pub fn emit_factory_deploy_entity(
    entity_name: &str,
    var_name: &str,
    deploy_args: &[String],
    out: &mut String,
) {
    let fn_name = factory_deploy_fn_name(entity_name);
    if deploy_args.is_empty() {
        out.push_str(&format!(
            "        {} = {}(payable(address({}.{}())));\n",
            var_name,
            entity_name,
            CAMBRIAN_FACTORY_VAR,
            fn_name
        ));
    } else {
        out.push_str(&format!(
            "        {} = {}(payable(address({}.{}({}))));\n",
            var_name,
            entity_name,
            CAMBRIAN_FACTORY_VAR,
            fn_name,
            deploy_args.join(", ")
        ));
    }
}

/// A test-side value is literally zero (`0`, `uint256(0)`).
pub(crate) fn is_zero_value(v: &str) -> bool {
    matches!(v.trim(), "0" | "uint256(0)")
}

/// `<target> = <Entity>(payable(address(factory.deploy<E>(args))))` carrying
/// `value`. A payable `deploy*` takes `{value: v}`; a nonpayable one
/// (`evm.allow_constructor_payable: false`) is reached by a low-level call
/// that reverts as the EVM does, unless the value is literally zero.
/// `decl` is the target's type when the assignment declares it.
pub(crate) fn emit_factory_deploy_valued(
    entity_name: &str,
    decl: Option<&str>,
    target: &str,
    deploy_args: &[String],
    value: Option<&str>,
    payable: bool,
    out: &mut String,
) {
    let fn_name = factory_deploy_fn_name(entity_name);
    let args = deploy_args.join(", ");
    let lhs = match decl {
        Some(ty) => format!("{ty} {target}"),
        None => target.to_string(),
    };
    match value {
        Some(v) if payable => out.push_str(&format!(
            "        {lhs} = {entity_name}(payable(address({CAMBRIAN_FACTORY_VAR}.{fn_name}{{value: {v}}}({args}))));\n"
        )),
        Some(v) if !is_zero_value(v) => {
            if let Some(ty) = decl {
                out.push_str(&format!("        {ty} {target};\n"));
            }
            let sep = if args.is_empty() { "" } else { ", " };
            out.push_str(&format!(
                "        {{\n            (bool __cbr_ok, bytes memory __cbr_data) = address({CAMBRIAN_FACTORY_VAR}).call{{value: {v}}}(abi.encodeWithSelector({CAMBRIAN_FACTORY_VAR}.{fn_name}.selector{sep}{args}));\n            if (!__cbr_ok) {{ assembly (\"memory-safe\") {{ revert(add(__cbr_data, 32), mload(__cbr_data)) }} }}\n            {target} = {entity_name}(payable(abi.decode(__cbr_data, (address))));\n        }}\n"
            ));
        }
        _ => out.push_str(&format!(
            "        {lhs} = {entity_name}(payable(address({CAMBRIAN_FACTORY_VAR}.{fn_name}({args}))));\n"
        )),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn factory_deploy_casts_through_payable_address() {
        let mut out = String::new();
        emit_factory_deploy_entity(
            "MultisigWallet",
            "_wallet",
            &["OWNER_1".into()],
            &mut out,
        );
        assert!(
            out.contains("MultisigWallet(payable(address(_cambrianFactory."),
            "{out}"
        );
        assert!(!out.contains("MultisigWallet(address("), "{out}");
    }
}
