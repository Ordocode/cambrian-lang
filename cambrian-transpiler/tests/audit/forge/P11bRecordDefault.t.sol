// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

pragma solidity ^0.8.24;

import "forge-std/Test.sol";
import "../src/_record-default-evm_project.sol";

/// `record_default.cam` on EVM, the reference for the Lean oracle
/// `record_default_oracle.lean`.
contract P11bRecordDefaultTest is Test {
    CambrianFactory internal factory;
    Defaults internal d;

    function setUp() public {
        factory = new CambrianFactory();
        d = Defaults(address(factory.deployDefaults()));
    }

    function test_RD_literal_default() public view {
        assertTrue(d.fresh());
        assertEq(d.fresh_weight(), 0);
        assertTrue(d.inner());
    }

    function test_RD_member_reset() public {
        assertEq(d.stored(), 10);
        assertFalse(d.stored_default());
        d.set(4);
        assertEq(d.stored(), 4);
        d.reset();
        assertEq(d.stored(), 0);
        assertTrue(d.stored_default());
    }

    function test_RD_vec_of_records_cleared() public {
        assertEq(d.count(), 0);
        d.add(1);
        d.add(2);
        assertEq(d.count(), 2);
        d.drop();
        assertEq(d.count(), 0);
        d.add(3);
        assertEq(d.count(), 1);
    }
}
