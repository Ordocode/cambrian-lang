// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

pragma solidity ^0.8.24;

import "forge-std/Test.sol";
import "../src/_cumul_eva09_this_self_call_project.sol";

/// PoC EVA-09: external self-call must record msg.sender == address(this).
contract CumulEva09SelfCallPoCTest is Test {
    CambrianFactory internal factory;
    SelfCall internal sut;

    function setUp() public {
        factory = new CambrianFactory();
        sut = SelfCall(address(factory.deploySelfCall()));
    }

    function test_DESIRED_EVA09_selfCallSenderIsThis() public {
        sut.outer();
        assertEq(
            sut.m_seen(),
            address(sut),
            "EVA-09: self-call must record address(this)"
        );
    }
}
