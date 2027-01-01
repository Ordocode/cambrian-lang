// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

pragma solidity ^0.8.24;

import "forge-std/Test.sol";
import "../src/_p3-mixed-sign-rule2-evm_project.sol";

/// P3b (SL-04 / C17, CSQ-003): mixed-sign Rule 2 carriers on EVM.
contract P3MixedSignRule2Test is Test {
    CambrianFactory internal factory;
    MixedSignRule2 internal target;

    function setUp() public {
        factory = new CambrianFactory();
        target = MixedSignRule2(address(factory.deployMixedSignRule2()));
    }

    function test_P3b_carrierOverflowPanics0x11() public {
        assertEq(target.pureAdd(type(int64).max - 1, 1), type(int64).max);
        assertEq(target.routeAdd(-5, 3), -2);
        vm.expectRevert(stdError.arithmeticError);
        target.pureAdd(type(int64).max, 1);
        vm.expectRevert(stdError.arithmeticError);
        target.routeAdd(type(int64).max, 1);
        assertEq(target.pureSub(0, type(int32).min + 1), type(int32).max);
        vm.expectRevert(stdError.arithmeticError);
        target.pureSub(0, type(int32).min);
        vm.expectRevert(stdError.arithmeticError);
        target.routeSub(0, type(int32).min);
        target.store(-1, 1);
        assertEq(target.m_sum(), 0);
        vm.expectRevert(stdError.arithmeticError);
        target.store(type(int64).max, 1);
    }

    function test_P3b_wideCarrierIsExact() public {
        int128 top = int128(type(int64).max) + int128(uint128(type(uint64).max));
        assertEq(target.pureWide(type(int64).max, type(uint64).max), top);
        assertEq(target.routeWide(type(int64).max, type(uint64).max), top);
        assertEq(target.routeWide(type(int64).min, 0), type(int64).min);
        assertEq(target.routeMul(type(int8).min, type(uint8).max), -32640);
    }

    /// C17: narrowing the int128 sum to int64 needs an explicit `as`, which is checked.
    function test_P3b_destinationNarrowingIsChecked() public {
        assertEq(target.routeNarrowed(type(int64).max, 0), type(int64).max);
        vm.expectRevert(stdError.arithmeticError);
        target.routeNarrowed(type(int64).max, 1);
    }

    function test_P3b_mixedComparisonsPreserveValues() public {
        assertTrue(target.pureLt(-1, 0));
        assertTrue(target.routeLt(-1, 0));
        assertFalse(target.pureLt(0, 0));
        assertFalse(target.routeLt(type(int64).max, uint64(type(int64).max)));
        assertFalse(target.pureEq(-1, type(uint128).max));
        assertFalse(target.routeEq(-1, type(uint128).max));
        assertTrue(target.routeEq(5, 5));
        target.guarded(-1, 0);
        vm.expectRevert(bytes("throw(7)"));
        target.guarded(0, 0);
    }
}
