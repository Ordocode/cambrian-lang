// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

pragma solidity ^0.8.24;

import "forge-std/Test.sol";
import "../src/_p3-reversed-ranges-evm_project.sol";

/// P3c (C31): reversed ranges are empty in value and action contexts.
contract P3ReversedRangesTest is Test {
    CambrianFactory internal factory;
    ReversedRanges internal target;

    function setUp() public {
        factory = new CambrianFactory();
        target = ReversedRanges(address(factory.deployReversedRanges()));
    }

    function _ticks(uint64 a, uint64 b) internal returns (Vm.Log[] memory) {
        vm.recordLogs();
        target.ticks(a, b);
        return vm.getRecordedLogs();
    }

    function _sticks(int64 a, int64 b) internal returns (int64[] memory out) {
        vm.recordLogs();
        target.sticks(a, b);
        Vm.Log[] memory logs = vm.getRecordedLogs();
        out = new int64[](logs.length);
        for (uint256 i = 0; i < logs.length; ++i) {
            out[i] = abi.decode(logs[i].data, (int64));
        }
    }

    function test_P3c_valueRanges() public {
        assertEq(target.pureSum(2, 5), 9);
        assertEq(target.sum(2, 5), 9);
        assertEq(target.pureSum(5, 2), 0);
        assertEq(target.sum(5, 2), 0);
        assertEq(target.sum(4, 4), 0);
        assertEq(target.sum(type(uint64).max - 1, type(uint64).max), type(uint64).max - 1);
        assertEq(target.pureCount(-3, 3), 6);
        assertEq(target.pureCount(3, -3), 0);
        assertEq(target.pureCount(type(int32).min, type(int32).min + 2), 2);
        assertEq(target.scount(-2, 2), 4);
        assertEq(target.scount(2, -2), 0);
        assertEq(target.scount(type(int64).max - 3, type(int64).max), 3);
    }

    function test_P3c_actionRanges() public {
        assertEq(_ticks(1, 4).length, 3);
        assertEq(_ticks(4, 1).length, 0);
        assertEq(_ticks(7, 7).length, 0);
        int64[] memory s = _sticks(-2, 2);
        assertEq(s.length, 4);
        assertEq(s[0], -2);
        assertEq(s[3], 1);
        assertEq(_sticks(1, -1).length, 0);
        s = _sticks(type(int64).min, type(int64).min + 2);
        assertEq(s.length, 2);
        assertEq(s[0], type(int64).min);
        assertEq(s[1], type(int64).min + 1);
        s = _sticks(type(int64).max - 1, type(int64).max);
        assertEq(s.length, 1);
        assertEq(s[0], type(int64).max - 1);
    }
}
