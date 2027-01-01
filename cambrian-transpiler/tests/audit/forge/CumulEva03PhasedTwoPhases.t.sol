// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

pragma solidity ^0.8.24;

import "forge-std/Test.sol";
import "../src/_cumul_eva03_phased_two_phases_project.sol";

/// PoC EVA-03 (identity-only): two ctor phases on the same member.
contract CumulEva03PhasedTwoPhasesPoCTest is Test {
    function test_DESIRED_EVA03_twoPhasesSameMember() public {
        CambrianFactory factory = new CambrianFactory();
        TwoPh t = TwoPh(address(factory.deployTwoPh(7)));
        assertEq(t.getN(), 3, "EVA-03: (0 + 1) * 3");
    }
}
