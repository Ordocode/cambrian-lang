// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! EVM codegen — deterministic-mode factory contract + CREATE2 helpers.

use super::route::{find_init_route, has_non_identity_init_params};
use crate::ast::{Entity, Member, Program};
use crate::codegen::solidity::core::ctx::EvmCtx;
use crate::codegen::solidity::core::scratch::EmitScratch;
use crate::codegen::solidity::core::types::*;
use std::cell::RefCell;

/// Revert payload for unauthorized `CambrianFactory.deploy*` (SMAFD U7 / Run #13 platform table).
/// Must match `expect throw platform::FactoryUnauthorized` harness lowering.
pub(crate) const FACTORY_UNAUTHORIZED_THROW_MSG: &str =
    crate::platform_throw::FACTORY_UNAUTHORIZED_THROW_MSG;

// ---------------------------------------------------------------------------
// Factory generation
// ---------------------------------------------------------------------------

/// CREATE2 address expression inlined in `deploy*` / `predict*`. Every use
/// hashes the creation code the constructor stored in code pages.
fn gen_factory_create2_address_expr(entity_name: &str, abi_encode_args: &[String]) -> String {
    format!(
        "address(uint160(uint256(keccak256(abi.encodePacked(\n\
         \x20           bytes1(0xff), address(this), bytes32(0),\n\
         \x20           keccak256(abi.encodePacked(_loadCreationCode(keccak256(\"{}\")), abi.encode({})))\n\
         \x20       )))))",
        entity_name,
        abi_encode_args.join(", ")
    )
}

/// A deploy parameter's type as the factory (outside the entity's contract)
/// names it: an enum or record declared inside the entity is `Entity.Name`.
fn outside_type(entity: &Entity, ty: &crate::ast::Type, ctx: &EvmCtx) -> String {
    let sol = sol_type_entity(entity, ty, true, ctx);
    match ty {
        crate::ast::Type::Simple(name)
            if (entity.enums.iter().any(|e| &e.name == name) || entity.records.iter().any(|r| &r.name == name))
                && sol.split_whitespace().next() == Some(name.as_str()) =>
        {
            format!("{}.{sol}", entity.name)
        }
        _ => sol,
    }
}

/// Generate the ICambrianFactory interface.
pub(super) fn gen_factory_interface(
    program: &Program,
    ctx: &EvmCtx,
    _scratch: &RefCell<EmitScratch>,
) -> String {
    let mut out = "interface ICambrianFactory {\n".to_string();

    for entity in &program.entities {
        let identity_params: Vec<String> = entity
            .members
            .iter()
            .filter(|m| m.is_identity)
            .map(|m| format!("{} {}_", outside_type(entity, &m.ty, ctx), m.name))
            .collect();

        let init_params: Vec<String> = find_init_route(entity)
            .map(|r| {
                let identity: Vec<String> =
                    entity.members.iter().filter(|m| m.is_identity).map(|m| format!("{}_", m.name)).collect();
                let names = crate::codegen::solidity::core::checked::distinct_names(
                    &identity,
                    r.params.iter().map(|p| sol_sanitize_ident(&p.name)),
                );
                r.params
                    .iter()
                    .zip(names)
                    .map(|(p, name)| format!("{} {}", outside_type(entity, &p.ty, ctx), name))
                    .collect()
            })
            .unwrap_or_default();

        let all_deploy_params: Vec<&str> = identity_params
            .iter()
            .map(|s| s.as_str())
            .chain(init_params.iter().map(|s| s.as_str()))
            .collect();

        out.push_str(&format!(
            "    function deploy{}({}) external{} returns (address);\n",
            entity.name,
            all_deploy_params.join(", "),
            if ctx.allow_constructor_payable { " payable" } else { "" }
        ));

        let predict_params = identity_params.join(", ");
        out.push_str(&format!(
            "    function predict{}({}) external view returns (address);\n",
            entity.name, predict_params
        ));
    }
    if !ctx.upgrades.is_empty() {
        out.push_str("    function initialImplementation(bytes32 key) external view returns (address);\n");
    }

    out.push_str("}\n");
    out
}

/// Generate the CambrianFactory contract.
pub(super) fn gen_factory_contract(
    program: &Program,
    ctx: &EvmCtx,
    _scratch: &RefCell<EmitScratch>,
) -> String {
    let mut out = CREATION_CODE_PAGE.to_string();
    out.push_str("contract CambrianFactory {\n");
    out.push_str("    event Deployed(string entityType, address instance);\n\n");
    out.push_str("    event CreationCodeStored(bytes32 indexed entityKey, uint256 indexed pageIndex, address indexed page, uint256 payloadBytes);\n");
    // Only the factory owner (bootstrap / tests) or contracts previously
    // deployed by this factory may call deployX — EOAs cannot occupy
    // identity-only CREATE2 slots (EVM-H2).
    out.push_str("    address public owner;\n");
    out.push_str("    mapping(address => bool) public isDeployed;\n\n");
    out.push_str("    mapping(bytes32 => address[]) private _creationPages;\n");
    out.push_str("    mapping(bytes32 => uint256) private _creationLengths;\n");
    out.push_str("    mapping(bytes32 => bytes32) private _creationHashes;\n\n");
    if !ctx.upgrades.is_empty() {
        // The implementation each new proxy of an upgradeable entity starts with.
        out.push_str("    mapping(bytes32 => address) private _initialImplementations;\n\n");
        out.push_str("    function initialImplementation(bytes32 key) external view returns (address) {\n");
        out.push_str("        return _initialImplementations[key];\n    }\n\n");
    }
    out.push_str("    constructor() {\n");
    out.push_str("        owner = msg.sender;\n");
    for entity in &program.entities {
        // An upgradeable entity's CREATE2 subject is its proxy, so the pages
        // (and every `predict*` / authority hash) hold the proxy's code.
        let subject = match ctx.upgrade_policy(&entity.name) {
            Some(_) => {
                out.push_str(&format!(
                    "        _initialImplementations[keccak256(\"{0}\")] = address(new {0}());\n",
                    entity.name
                ));
                super::upgrade::proxy_name(&entity.name)
            }
            None => entity.name.clone(),
        };
        out.push_str(&format!(
            "        _storeCreationCode(keccak256(\"{}\"), type({}).creationCode);\n",
            entity.name, subject
        ));
    }
    out.push_str("    }\n\n");
    out.push_str(FACTORY_CREATION_STORAGE);

    for entity in &program.entities {
        let identity_members: Vec<&Member> =
            entity.members.iter().filter(|m| m.is_identity).collect();

        let identity_params: Vec<String> = identity_members
            .iter()
            .map(|m| format!("{} {}_", outside_type(entity, &m.ty, ctx), m.name))
            .collect();

        let init_params: Vec<String> = find_init_route(entity)
            .map(|r| {
                r.params
                    .iter()
                    .zip(factory_init_params(entity))
                    .map(|(p, name)| format!("{} {}", outside_type(entity, &p.ty, ctx), name))
                    .collect()
            })
            .unwrap_or_default();

        let all_deploy_params: Vec<&str> = identity_params
            .iter()
            .map(|s| s.as_str())
            .chain(init_params.iter().map(|s| s.as_str()))
            .collect();

        // deploy function
        out.push_str(&format!(
            "    function deploy{}({}) external{} returns (address) {{\n",
            entity.name,
            all_deploy_params.join(", "),
            if ctx.allow_constructor_payable { " payable" } else { "" }
        ));
        out.push_str(&format!(
            "        require(msg.sender == owner || isDeployed[msg.sender], \"{}\");\n",
            FACTORY_UNAUTHORIZED_THROW_MSG,
        ));
        if let Some(init) = find_init_route(entity) {
            use crate::analysis::deployment_authority::{resolve, DeploymentPrincipal};
            if let Some(authority) = resolve(program, entity, init).expect("validated constructor authority") {
                let checks = authority.any_of.iter().map(|principal| {
                    let address = match principal {
                        DeploymentPrincipal::IdentityAddress(member) => format!("{}_", member.name),
                        DeploymentPrincipal::EntityIdentity { entity, arguments } => {
                            let mut args = vec!["address(this)".to_string()];
                            args.extend(arguments.iter().map(|m| format!("{}_", m.name)));
                            gen_factory_create2_address_expr(&entity.name, &args)
                        }
                    };
                    format!("(msg.sender == {address})")
                }).collect::<Vec<_>>();
                // An owner is a bootstrap caller, never an override of authored authority.
                out.push_str(&format!("        require({}, \"throw({})\");\n",
                    checks.join(" || "), authority.rejection_code));
            }
        }

        // Constructor call: forward msg.value to the CREATE2 instance (EVM-H1).
        let ctor_args: Vec<String> = std::iter::once("address(this)".to_string())
            .chain(identity_members.iter().map(|m| format!("{}_", m.name)))
            .collect();

        // CREATE2 stays in the root factory; pages only hold immutable bytes.
        out.push_str(&format!(
            "        bytes memory _cam_initcode = abi.encodePacked(_loadCreationCode(keccak256(\"{}\")), abi.encode({}));\n",
            entity.name,
            ctor_args.join(", ")
        ));
        out.push_str("        require(_cam_initcode.length <= 49152, \"CambrianFactory: initcode too large\");\n");
        out.push_str(
            "        address _predicted = address(uint160(uint256(keccak256(abi.encodePacked(\n\
             \x20           bytes1(0xff), address(this), bytes32(0), keccak256(_cam_initcode)\n\
             \x20       )))));\n",
        );
        out.push_str(&format!(
            "        require(_predicted.code.length == 0, \"{}\");\n",
            crate::platform_throw::throw_revert_message(crate::platform_throw::CREATE2_OCCUPIED),
        ));
        // Pre-register so nested deploy from init/constructor can call deploy* (EVA-04).
        // Reverts roll back the mapping write together with the CREATE2.
        out.push_str("        isDeployed[_predicted] = true;\n");

        // A nonpayable entrypoint has already rejected value, so 0 is exact.
        let create_value = if ctx.allow_constructor_payable { "callvalue()" } else { "0" };
        out.push_str("        address _cam_deployed;\n");
        out.push_str(&format!(
            "        assembly (\"memory-safe\") {{\n\
             \x20           _cam_deployed := create2({}, add(_cam_initcode, 32), mload(_cam_initcode), 0)\n\
             \x20           if iszero(_cam_deployed) {{\n\
             \x20               let failure := mload(0x40)\n\
             \x20               returndatacopy(failure, 0, returndatasize())\n\
             \x20               revert(failure, returndatasize())\n\
             \x20           }}\n\
             \x20       }}\n",
            create_value
        ));
        out.push_str(&format!(
            "        {0} _instance = {0}(payable(_cam_deployed));\n",
            entity.name
        ));
        out.push_str(
            "        require(address(_instance) == _predicted, \"CambrianFactory: CREATE2 mismatch\");\n",
        );

        // Call initialize() if needed
        let upgrade = ctx.upgrade_policy(&entity.name);
        if upgrade.is_some() || has_non_identity_init_params(entity) {
            let init_arg_names: Vec<String> = find_init_route(entity)
                .map(|_| factory_init_params(entity))
                .unwrap_or_default();
            out.push_str(&format!(
                "        _instance.{}({});\n",
                upgrade.map_or("initialize", |p| p.bootstrap_name()),
                init_arg_names.join(", ")
            ));
        }

        out.push_str(&format!(
            "        emit Deployed(\"{}\", address(_instance));\n",
            entity.name
        ));
        out.push_str("        return address(_instance);\n");
        out.push_str("    }\n\n");

        // predict function
        let predict_params = identity_params.join(", ");
        out.push_str(&format!(
            "    function predict{}({}) external view returns (address) {{\n",
            entity.name, predict_params
        ));

        let mut predict_abi_encode_args = vec!["address(this)".to_string()];
        predict_abi_encode_args.extend(identity_members.iter().map(|m| format!("{}_", m.name)));

        out.push_str(
            "        // EIP-1014 CREATE2: keccak256(0xff || factory || salt || initcodehash)\n",
        );
        out.push_str(&format!(
            "        return {};\n",
            gen_factory_create2_address_expr(&entity.name, &predict_abi_encode_args)
        ));

        out.push_str("    }\n\n");
    }

    out.push_str("}\n");
    out
}

/// The `deployX` parameter names of `entity`'s init-route parameters: each
/// [`factory_init_param`] spelling, kept distinct from the identity
/// parameters (`<member>_`) and from each other.
fn factory_init_params(entity: &Entity) -> Vec<String> {
    let identity: Vec<String> =
        entity.members.iter().filter(|m| m.is_identity).map(|m| format!("{}_", m.name)).collect();
    let params = find_init_route(entity).map(|r| r.params.as_slice()).unwrap_or_default();
    crate::codegen::solidity::core::checked::distinct_names(&identity, params.iter().map(|p| factory_init_param(&p.name)))
}

/// Init-route parameter as a `deployX` parameter. Names of factory state and
/// locals get a `_` prefix: `owner` would otherwise turn the authorization
/// check into `msg.sender == <argument>`.
fn factory_init_param(name: &str) -> String {
    let name = sol_sanitize_ident(name);
    if matches!(
        name.as_str(),
        "owner"
            | "isDeployed"
            | "_instance"
            | "_predicted"
            | "_cam_initcode"
            | "_cam_deployed"
            | "_creationPages"
            | "_creationLengths"
            | "_creationHashes"
            | "_loadCreationCode"
            | "_storeCreationCode"
            | "_initialImplementations"
            | "initialImplementation"
    ) {
        format!("_{}", name)
    } else {
        name
    }
}

// A page's runtime is `STOP ++ payload`: the creation bytes are data, never a
// callable implementation, and the STOP prefix keeps an arbitrary payload from
// being read as EOF code. 24,575 payload bytes keep each page under EIP-170.
const CREATION_CODE_PAGE: &str = r#"contract __CamCreationCodePage {
    constructor(bytes memory data, uint256 offset, uint256 length) {
        require(length > 0 && length <= 24575 && offset <= data.length &&
            length <= data.length - offset, "CambrianFactory: invalid code page");
        bytes memory page = new bytes(length + 1);
        assembly ("memory-safe") {
            let source := add(add(data, 32), offset)
            let destination := add(page, 33)
            let wordEnd := and(length, not(31))
            let i := 0
            for { } lt(i, wordEnd) { i := add(i, 32) } {
                mstore(add(destination, i), mload(add(source, i)))
            }
            for { } lt(i, length) { i := add(i, 1) } {
                mstore8(add(destination, i), byte(0, mload(add(source, i))))
            }
            return(add(page, 32), add(length, 1))
        }
    }
}

"#;

const FACTORY_CREATION_STORAGE: &str = r#"    function _storeCreationCode(bytes32 key, bytes memory code) private {
        require(code.length > 0 && code.length <= 49152, "CambrianFactory: invalid creation code");
        _creationLengths[key] = code.length;
        _creationHashes[key] = keccak256(code);
        for (uint256 offset; offset < code.length;) {
            uint256 length = code.length - offset;
            if (length > 24575) length = 24575;
            address page = address(new __CamCreationCodePage(code, offset, length));
            uint256 pageIndex = _creationPages[key].length;
            _creationPages[key].push(page);
            emit CreationCodeStored(key, pageIndex, page, length);
            offset += length;
        }
    }

    function _loadCreationCode(bytes32 key) private view returns (bytes memory code) {
        code = new bytes(_creationLengths[key]);
        require(code.length > 0, "CambrianFactory: missing creation code");
        uint256 offset;
        for (uint256 i; i < _creationPages[key].length; ++i) {
            address page = _creationPages[key][i];
            uint256 size = page.code.length;
            require(size > 1 && size <= 24576, "CambrianFactory: invalid code page size");
            uint256 payload = size - 1;
            require(payload <= code.length - offset, "CambrianFactory: code page overflow");
            assembly ("memory-safe") {
                extcodecopy(page, add(add(code, 32), offset), 1, payload)
            }
            offset += payload;
        }
        require(offset == code.length && keccak256(code) == _creationHashes[key],
            "CambrianFactory: creation code integrity");
    }

"#;
