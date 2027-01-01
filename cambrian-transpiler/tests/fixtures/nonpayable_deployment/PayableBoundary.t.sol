// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

pragma solidity ^0.8.24;
import "forge-std/Test.sol";
import "../src/_project_project.sol";

contract PayableBoundary is Test {
    function testFuzz_payableProfileForwardsValue(uint96 amount) public {
        vm.assume(amount > 0);
        vm.deal(address(this), amount);
        CambrianFactory factory = new CambrianFactory();
        address child = factory.deployDeploymentChild{value: amount}(4, 11);
        assertEq(child.balance, amount);
        assertEq(address(factory).balance, 0);
        assertEq(DeploymentChild(payable(child)).value(), 11);
    }
}
