// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

pragma solidity ^0.8.24;

import "forge-std/Test.sol";
import "../src/_cumul_eva01_private_route_project.sol";

/// PoC EVA-01: private route must NOT be externally callable.
contract CumulEva01PrivatePoCTest is Test {
    CambrianFactory internal factory;
    Vault internal vault;

    function setUp() public {
        factory = new CambrianFactory();
        vault = Vault(address(factory.deployVault()));
    }

    function test_DESIRED_EVA01_privateRouteNotCallable() public {
        (bool ok,) = address(vault).call(abi.encodeWithSignature("credit(uint256)", 100));
        assertFalse(ok, "EVA-01: internal credit must not be reachable externally");
        assertEq(vault.m_balance(), 0, "EVA-01: balance unchanged");
    }
}
