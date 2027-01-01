// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

pragma solidity ^0.8.24;

import "forge-std/Test.sol";
import "../src/_p3-stdlib-carrier-edges-evm_project.sol";

/// P3a (SL-06 / SL-28 / SL-29): conversion helpers and `std::math` edges.
contract P3StdCarrierEdgesTest is Test {
    CambrianFactory internal factory;
    StdCarrierEdges internal target;

    function setUp() public {
        factory = new CambrianFactory();
        target = StdCarrierEdges(address(factory.deployStdCarrierEdges()));
    }

    function test_P3a_narrowingCastsPanic0x11() public {
        assertEq(target.narrowU8(255), 255);
        vm.expectRevert(stdError.arithmeticError);
        target.narrowU8(256);
        assertEq(target.negToU64(0), 0);
        vm.expectRevert(stdError.arithmeticError);
        target.negToU64(-1);
        assertEq(target.narrowI8(-128), -128);
        vm.expectRevert(stdError.arithmeticError);
        target.narrowI8(-129);
        vm.expectRevert(stdError.arithmeticError);
        target.narrowI8(128);
    }

    function test_P3a_resultsOutsideCarrierPanic0x11() public {
        assertEq(target.pureMuldiv(type(uint64).max, 2, 2), type(uint64).max);
        assertEq(target.routeMuldiv(type(uint64).max, 2, 2), type(uint64).max);
        vm.expectRevert(stdError.arithmeticError);
        target.pureMuldiv(2 ** 63, 4, 1);
        vm.expectRevert(stdError.arithmeticError);
        target.routeMuldiv(2 ** 63, 4, 1);
        assertEq(target.pureAbs(type(int64).min + 1), type(int64).max);
        vm.expectRevert(stdError.arithmeticError);
        target.pureAbs(type(int64).min);
        assertEq(target.purePow(2, 7), 128);
        vm.expectRevert(stdError.arithmeticError);
        target.purePow(2, 8);
        vm.expectRevert(stdError.arithmeticError);
        target.routePow(16, 2);
    }

    function test_P3a_zeroDivisorPanic0x12() public {
        vm.expectRevert(stdError.divisionError);
        target.muldivWide(0, 5, 0);
        vm.expectRevert(stdError.divisionError);
        target.divcWide(0, 0);
        vm.expectRevert(stdError.divisionError);
        target.divrWide(1, 0);
    }

    function test_P3a_edgesWithoutIntermediateOverflow() public {
        assertEq(target.divcWide(type(uint256).max, 2), 2 ** 255);
        assertEq(target.divcWide(type(uint256).max, 1), type(uint256).max);
        assertEq(target.divcWide(0, 7), 0);
        assertEq(target.divrWide(type(uint256).max, 2), 2 ** 255);
        assertEq(target.divrWide(type(uint256).max - 1, type(uint256).max), 1);
        assertEq(target.divrWide(7, 2), 4);
        assertEq(target.divrWide(5, 3), 2);
        assertEq(target.powWide(2 ** 128, 1), 2 ** 128);
        assertEq(target.powWide(3, 0), 1);
        assertEq(target.powWide(2, 255), 2 ** 255);
        assertEq(target.modpow2Wide(type(uint256).max, 256), type(uint256).max);
        assertEq(target.modpow2Wide(type(uint256).max, 300), type(uint256).max);
        assertEq(target.modpow2Wide(0xff, 4), 0x0f);
    }
}
