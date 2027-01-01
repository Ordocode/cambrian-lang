// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

pragma solidity ^0.8.24;

import "forge-std/Test.sol";
import "../src/_cumul_eva09_self_forward_project.sol";

/// PoC EVA-09 (confused deputy): outsiders must not reach a private route by
/// making the contract call its own self-call wrapper.
contract CumulEva09SelfForwardPoCTest is Test {
    CambrianFactory internal factory;
    Vault internal v;

    function setUp() public {
        factory = new CambrianFactory();
        v = Vault(address(factory.deployVault()));
    }

    function test_DESIRED_EVA09_legitSelfSendReachesPrivate() public {
        v.outer();
        assertEq(v.m_granted(), 1, "EVA-09: same-entity send runs the private route");
    }

    function test_DESIRED_EVA09_forwardCannotReachPrivate() public {
        vm.prank(address(0xBAD));
        try v.forward(address(v), abi.encodeWithSignature("_camSelf_grant()")) {} catch {}
        assertEq(v.m_granted(), 0, "EVA-09: private grant reached through forward()");
    }
}
