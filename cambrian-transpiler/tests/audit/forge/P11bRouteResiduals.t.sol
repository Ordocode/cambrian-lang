// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

pragma solidity ^0.8.24;

import "forge-std/Test.sol";
import "../src/_route-residuals-evm_project.sol";

/// `route_residuals.cam` on EVM, the reference for the Lean oracle
/// `route_residuals_oracle.lean` (`lean.numerics: overflow-panic`).
contract P11bRouteResidualsTest is Test {
    CambrianFactory internal factory;
    RouteProbe internal p;

    function setUp() public {
        factory = new CambrianFactory();
        factory.deployPeeker();
        p = RouteProbe(address(factory.deployRouteProbe()));
    }

    function _expectLog(uint64[2] memory ks, uint256[2] memory vs) internal {
        Vm.Log[] memory logs = vm.getRecordedLogs();
        assertEq(logs.length, 2);
        for (uint256 i = 0; i < 2; ++i) {
            assertEq(logs[i].topics[0], keccak256("Seen(uint64,uint256)"));
            (uint64 k, uint256 v) = abi.decode(logs[i].data, (uint64, uint256));
            assertEq(k, ks[i]);
            assertEq(v, vs[i]);
        }
    }

    function test_R_branch_var() public {
        assertEq(p.pick(20), 21000);
        assertEq(p.pick(5), 106);
        assertEq(p.maybe(20), 21);
        assertEq(p.maybe(5), 0);
    }

    function test_R_for_over_storage() public {
        p.put(3, 1);
        p.put(1, 2);
        p.put(2, 3);
        p.drop(3);
        p.add(7);
        p.add(8);
        vm.recordLogs();
        p.walk();
        _expectLog([uint64(2), 1], [uint256(3), 2]);
        vm.recordLogs();
        p.walk_keys();
        _expectLog([uint64(2), 1], [uint256(0), 0]);
        vm.recordLogs();
        p.walk_values();
        _expectLog([uint64(0), 0], [uint256(3), 2]);
        vm.recordLogs();
        p.walk_vec();
        _expectLog([uint64(1), 1], [uint256(7), 8]);
    }

    function test_R_record_member_and_binders() public {
        p.set_span(30, 10);
        assertEq(p.span_width(), 20);
        assertEq(p.span_marks(), 3);
        assertEq(p.get_diff(), 290);
        assertEq(p.k(), 14);
    }

    function test_R_sys_spellings() public {
        vm.roll(5);
        vm.chainId(31337);
        assertEq(p.blk(), 10);
        assertEq(p.chain(), 31337);
    }
}
