// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

pragma solidity ^0.8.24;
import "forge-std/Test.sol";
import "../src/_project_project.sol";

// Independent probe of compiler output; never patches generated contracts.
contract NonpayableBoundary is Test {
    function test_zeroValueDeployInitializesNestedChild() public {
        CambrianFactory factory = new CambrianFactory();
        address root = factory.deployDeploymentRoot(1, 7);
        address child = factory.predictDeploymentChild(1);
        assertEq(DeploymentRoot(root).child(), child);
        assertEq(DeploymentChild(child).value(), 7);
        assertTrue(factory.isDeployed(root));
        assertTrue(factory.isDeployed(child));
        assertEq(root.balance + child.balance + address(factory).balance, 0);
    }

    function testFuzz_nonzeroValueRejectsBeforeRegistration(uint96 amount) public {
        vm.assume(amount > 0);
        vm.deal(address(this), amount);
        CambrianFactory factory = new CambrianFactory();
        address root = factory.predictDeploymentRoot(2);
        address child = factory.predictDeploymentChild(2);
        (bool ok,) = address(factory).call{value: amount}(
            abi.encodeCall(factory.deployDeploymentRoot, (2, 9))
        );
        assertFalse(ok);
        assertEq(address(this).balance, amount);
        assertEq(address(factory).balance + root.balance + child.balance, 0);
        assertEq(root.code.length + child.code.length, 0);
        assertFalse(factory.isDeployed(root));
        assertFalse(factory.isDeployed(child));
        // Rejection must not consume the deterministic identity.
        assertEq(factory.deployDeploymentRoot(2, 9), root);
        assertEq(DeploymentChild(child).value(), 9);
    }

    function test_directNonpayableConstructorRejectsValue() public {
        CambrianFactory factory = new CambrianFactory();
        vm.deal(address(this), 1 ether);
        bytes memory initcode = abi.encodePacked(
            type(DeploymentChild).creationCode, abi.encode(address(factory), uint256(3))
        );
        address deployed;
        assembly { deployed := create(1000000000000000000, add(initcode, 32), mload(initcode)) }
        assertEq(deployed, address(0));
        assertEq(address(this).balance, 1 ether);
    }
}
