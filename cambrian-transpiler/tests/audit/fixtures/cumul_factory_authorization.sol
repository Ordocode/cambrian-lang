// Copyright (C) 2025-2026 The Cambrian Authors

// SPDX-License-Identifier: GPL-3.0-only
pragma solidity ^0.8.24;
import "forge-std/Test.sol";
import "../src/_@PROJECT@_project.sol";

contract FactoryAuthorizationTest is Test {
    CambrianFactory _cambrianFactory;
    function setUp() public { _cambrianFactory = new CambrianFactory(); }

    function test_unauthorized_deploy() public {
        address admin = address(0xa01);
        address treasury = address(0xa02);
        vm.prank(address(0xbad));
        vm.expectRevert(bytes("throw(90001)"));
        _cambrianFactory.deployVault(0, admin, treasury, 100);
    }

    function test_unauthorized_computed_arg() public {
        uint256 identity = 0;
        address principal = _cambrianFactory.predictPeer();
        address treasury = address(0xa02);
        uint256 amount = uint256(1);
        vm.prank(address(0xbad));
        vm.expectRevert(bytes("throw(90001)"));
        _cambrianFactory.deployVault(identity, principal, treasury, amount);
    }
}
