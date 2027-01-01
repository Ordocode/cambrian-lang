// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

pragma solidity ^0.8.24;

import "forge-std/Test.sol";
import "../src/_cumul-eva04_project.sol";

/// EVA-04: nested deploy in init route must succeed (factory pre-registers CREATE2 slot).
contract CumulEva04NestedDeployPoCTest is Test {
    CambrianFactory internal factory;

    function setUp() public {
        factory = new CambrianFactory();
    }

    function test_DESIRED_EVA04_nestedDeployInInitSucceeds() public {
        Parent p = Parent(address(factory.deployParent()));
        assertTrue(address(p) != address(0), "EVA-04: Parent deploy must succeed");
        address child = factory.predictChild();
        assertGt(child.code.length, 0, "EVA-04: nested deploy must create Child");
        assertEq(Child(child).m_x(), 42, "EVA-04: Child initialized with 42");
    }
}
