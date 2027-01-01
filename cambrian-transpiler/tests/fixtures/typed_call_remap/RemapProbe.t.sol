// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only
pragma solidity ^0.8.24;

// Plan `typed-call-failure-remap`, cases 3 and 4: an outside caller passes any
// address as an `Address<Token>` argument. A target without code, and a
// contract whose reply does not decode as the declared `bool`, are remapped
// to the route's error like a revert, and nothing of the route persists.

import "forge-std/Test.sol";
import "../src/_pool_project.sol";
import "../src/Pool.sol";

contract RemapProbe is Test {
    CambrianFactory internal factory;
    Pool internal pool;

    function setUp() public {
        factory = new CambrianFactory();
        pool = Pool(payable(factory.deployPool()));
    }

    function test_malformed_reply_is_112() public {
        address weird = factory.deployWeird();
        vm.expectRevert(bytes("throw(112)"));
        pool.pay(weird, address(0xa1));
        assertEq(pool.count(), 0);
    }

    function test_target_without_code_is_112() public {
        vm.expectRevert(bytes("throw(112)"));
        pool.pay(address(0xdead), address(0xa1));
        assertEq(pool.count(), 0);
    }

    function test_zero_target_keeps_the_callers_guard() public {
        vm.expectRevert(bytes("Cambrian EVM: zero send destination"));
        pool.pay(address(0), address(0xa1));
    }
}
