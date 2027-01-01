// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

pragma solidity ^0.8.24;

import "forge-std/Test.sol";
import "../src/_pw3-stdlib-pow-evm_project.sol";

/// PW3-G-009 / SL-28: `std::math::pow(2, 64)` on `u64` is outside the carrier `u64`: Panic(0x11).
contract Pw3StdPowOverflowTest is Test {
    CambrianFactory internal factory;
    StdPowOverflow internal target;

    function setUp() public {
        factory = new CambrianFactory();
        target = StdPowOverflow(address(factory.deployStdPowOverflow()));
    }

    function test_PW3_G009_stdPowOverflowReverts() public {
        vm.expectRevert(stdError.arithmeticError);
        target.powOverflow();
    }
}
