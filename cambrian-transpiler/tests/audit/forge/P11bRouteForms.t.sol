// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

pragma solidity ^0.8.24;

import "forge-std/Test.sol";
import "../src/_route-forms-evm_project.sol";

/// `route_forms.cam` on EVM, the reference for the Lean oracle
/// `route_forms_oracle.lean` (`lean.numerics: overflow-panic`).
contract P11bRouteFormsTest is Test {
    CambrianFactory internal factory;
    FormProbe internal p;

    function setUp() public {
        factory = new CambrianFactory();
        p = FormProbe(address(factory.deployFormProbe()));
    }

    function test_RF_macros() public {
        p.bump(3);
        p.bump(10);
        assertEq(p.n(), 17);
        vm.expectRevert(bytes("throw(1)"));
        p.bump(0);
        vm.expectRevert(bytes("throw(2)"));
        p.bump(50);
    }

    function test_RF_vec_reset_and_committed_map() public {
        address a = address(7);
        address b = address(8);
        p.put(a, 5);
        p.put(a, 2);
        assertEq(p.snap(), 2);
        assertEq(p.size(), 2);
        p.clear();
        assertEq(p.size(), 0);
        p.put(b, 1);
        assertEq(p.size(), 1);
        assertEq(p.snap(), 1);
    }

    function test_RF_closure_deref() public {
        uint64[] memory xs = new uint64[](3);
        xs[0] = 1;
        xs[1] = 3;
        xs[2] = 5;
        p.sum(xs);
        assertEq(p.total(), 8);
    }

    function test_RF_libraries() public {
        p.lib(1, 2, 3);
        assertEq(p.libs(), 30);
        vm.expectRevert(bytes("throw(3)"));
        p.lib(0, 2, 3);
        vm.expectRevert(bytes("throw(4)"));
        p.lib(500, 500, 1);
    }
}
