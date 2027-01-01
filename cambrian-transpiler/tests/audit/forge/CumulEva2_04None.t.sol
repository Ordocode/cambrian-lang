// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

pragma solidity ^0.8.24;

import "forge-std/Test.sol";
import "../src/_cumul_eva2_04_none_sentinel_project.sol";

contract CumulEva2_04NonePoCTest is Test {
    CambrianFactory internal factory;
    OptNone internal sut;

    function setUp() public {
        factory = new CambrianFactory();
        sut = OptNone(address(factory.deployOptNone()));
    }

    function test_DESIRED_EVA2_04_someZeroNotConfusedWithNone() public view {
        Option_uint256 memory someZero = Option_uint256({
            tag: Option_uint256_Tag.Some,
            some_0: 0
        });
        assertEq(
            sut.classify(someZero),
            0,
            "EVA2-04: some(0) must take some arm, not none sentinel"
        );

        Option_uint256 memory noneOpt = Option_uint256({
            tag: Option_uint256_Tag.None,
            some_0: 0
        });
        assertEq(sut.classify(noneOpt), 111, "EVA2-04: none arm returns 111");
    }
}
