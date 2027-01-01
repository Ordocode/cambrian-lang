// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

pragma solidity ^0.8.24;
import "forge-std/Test.sol";
import "../src/_authority_project.sol";

contract AuthorityTest is Test {
    CambrianFactory factory;
    function setUp() public { factory = new CambrianFactory(); }

    function assertVacant(address target) internal view {
        assertEq(target.code.length, 0);
        assertFalse(factory.isDeployed(target));
    }

    function testFuzz_factoryOwnerCannotOccupyRegistry(uint256 key) public {
        address token = factory.predictAuthorityRoot(key);
        vm.expectRevert(bytes("throw(710)"));
        factory.deployAuthorityRegistry(token);
        assertVacant(factory.predictAuthorityRegistry(token));
        assertEq(factory.deployAuthorityRoot(key), token);
        assertTrue(factory.isDeployed(factory.predictAuthorityRegistry(token)));
    }

    function testFuzz_factoryOwnerCannotOccupyHolding(uint256 order) public {
        address token = factory.deployAuthorityRoot(1);
        vm.expectRevert(bytes("throw(712)"));
        factory.deployAuthorityHolding(token, order);
        assertVacant(factory.predictAuthorityHolding(token, order));
        AuthorityRoot(token).allocate(order);
        assertTrue(factory.isDeployed(factory.predictAuthorityHolding(token, order)));
    }

    function test_foreignRegisteredEntityCannotOccupyEitherNamespace() public {
        AuthorityStranger stranger = AuthorityStranger(factory.deployAuthorityStranger());
        address token = factory.predictAuthorityRoot(1);
        vm.expectRevert(bytes("throw(710)"));
        stranger.occupyRegistry(token);
        assertVacant(factory.predictAuthorityRegistry(token));
        vm.expectRevert(bytes("throw(712)"));
        stranger.occupyHolding(token, 1);
        assertVacant(factory.predictAuthorityHolding(token, 1));
        factory.deployAuthorityRoot(1);
        AuthorityRoot(token).allocate(1);
    }

    function test_tokenItselfCannotBypassRegistryAuthority() public {
        address token = factory.deployAuthorityRoot(1);
        vm.expectRevert(bytes("throw(712)"));
        AuthorityRoot(token).occupy(1);
        assertVacant(factory.predictAuthorityHolding(token, 1));
    }

    function test_otherRegistryCannotOccupyAndCollisionStillRejects() public {
        address token = factory.deployAuthorityRoot(1);
        address other = factory.deployAuthorityRoot(2);
        vm.prank(factory.predictAuthorityRegistry(other));
        vm.expectRevert(bytes("throw(712)"));
        factory.deployAuthorityHolding(token, 1);
        assertVacant(factory.predictAuthorityHolding(token, 1));
        AuthorityRoot(token).allocate(1);
        vm.expectRevert(bytes("throw(90002)"));
        AuthorityRoot(token).allocate(1);
        assertTrue(factory.isDeployed(factory.predictAuthorityHolding(token, 1)));
    }

    function test_parameterizedInitializerEnforcesAuthorityAndRollsBack() public {
        vm.expectRevert(bytes("throw(713)"));
        factory.deployAuthorityParamChild(address(0x1234), 1, 7);
        assertVacant(factory.predictAuthorityParamChild(address(0x1234), 1));
        vm.expectRevert(bytes("throw(714)"));
        factory.deployAuthorityParamChild(address(this), 1, 0);
        assertVacant(factory.predictAuthorityParamChild(address(this), 1));
        address child = factory.deployAuthorityParamChild(address(this), 1, 7);
        assertEq(AuthorityParamChild(child).seed(), 7);
    }
}
