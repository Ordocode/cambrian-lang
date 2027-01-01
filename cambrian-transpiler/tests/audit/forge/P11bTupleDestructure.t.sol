// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

pragma solidity ^0.8.24;

import "forge-std/Test.sol";
import "../src/_tuple-destructure-evm_project.sol";

/// `tuple_destructure.cam` on EVM, the reference for the Lean oracle
/// `tuple_destructure_oracle.lean`.
contract P11bTupleDestructureTest is Test {
    CambrianFactory internal factory;
    Destructure internal d;

    function setUp() public {
        factory = new CambrianFactory();
        d = Destructure(address(factory.deployDestructure()));
    }

    function test_TD_std_math() public view {
        assertEq(d.dm(17, 5), 3002);
        assertEq(d.dm_wild(17, 5), 3);
        assertEq(d.mm(9, 4), 5);
        assertEq(d.mm(4, 9), 5);
    }

    function test_TD_library_mixed_tuple() public view {
        address who = address(0xBEEF);
        assertEq(d.lib(who, 7), 7);
        assertEq(d.lib(who, 0), 0);
        assertEq(d.lib_dot(who, 7), who);
    }
}
