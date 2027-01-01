// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

pragma solidity ^0.8.24;

import "forge-std/Test.sol";
import "../src/_pw3-stdlib-abs-evm_project.sol";

/// PW3-G-009 / SL-06: `std::math::abs(i64::MIN)` is outside `i64`: Panic(0x11).
contract Pw3StdAbsI64MinTest is Test {
    CambrianFactory internal factory;
    StdAbsI64Min internal target;

    function setUp() public {
        factory = new CambrianFactory();
        target = StdAbsI64Min(address(factory.deployStdAbsI64Min()));
    }

    function test_PW3_G009_stdAbsI64MinReverts() public {
        vm.expectRevert(stdError.arithmeticError);
        target.absMin();
    }
}
