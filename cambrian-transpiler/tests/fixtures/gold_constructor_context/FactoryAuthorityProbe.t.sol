// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

// Independent compiler regression probe, not a generated product artifact.
pragma solidity ^0.8.24;

import "forge-std/Test.sol";
import "../src/_gold_constructor_context_project.sol";

contract FactoryAuthorityProbe is Test {
    function test_unauthorized_factory_caller_still_rejected() public {
        CambrianFactory factory = new CambrianFactory();
        vm.prank(address(100));
        vm.expectRevert(bytes("throw(90001)"));
        factory.deployEmptyContext();
    }

    function test_factory_owner_can_deploy() public {
        CambrianFactory factory = new CambrianFactory();
        address instance = address(factory.deployEmptyContext());
        assertGt(instance.code.length, 0);
    }
}
