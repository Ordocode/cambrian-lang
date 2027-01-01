// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

pragma solidity ^0.8.24;

import "forge-std/Test.sol";
import "../src/_cumul_eva06_member_default_order_project.sol";

contract CumulEva06DefaultOrderPoCTest is Test {
    CambrianFactory internal factory;

    function setUp() public {
        factory = new CambrianFactory();
    }

    function test_DESIRED_EVA06_initTransformReadsDefaultBeforeAssign() public {
        Acc a = Acc(address(factory.deployAcc(10)));
        // Lean SSOT: init transforms read the pre-constructor state (defaults),
        // so m_sum = default m_base (0) + 10, not the freshly assigned 5 + 10.
        assertEq(a.getSum(), 10, "EVA-06: m_sum init transform reads pre-constructor m_base (0+10), as in Lean");
    }
}
