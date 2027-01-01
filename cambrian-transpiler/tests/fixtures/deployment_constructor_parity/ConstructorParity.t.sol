// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

pragma solidity ^0.8.24;
import "forge-std/Test.sol";
import "../src/_parity_project.sol";

contract ConstructorParityTest is Test {
    function test_nestedDeployExecutesGuardAndRollsBackInEvm() public {
        CambrianFactory factory = new CambrianFactory();
        DeploymentParent parent = DeploymentParent(factory.deployDeploymentParent());
        vm.expectRevert(bytes("throw(702)"));
        parent.spawn(0);
        assertEq(factory.predictGuardedChild(address(parent), 1).code.length, 0);
        assertEq(factory.predictGrandchild(1).code.length, 0);
        parent.spawn(7);
        assertEq(GuardedChild(factory.predictGuardedChild(address(parent), 1)).seed(), 7);
        assertGt(factory.predictGrandchild(1).code.length, 0);
    }
}
