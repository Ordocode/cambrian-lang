// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.24;

import "forge-std/Test.sol";
import "../src/_hoisted-explicit-else_project.sol";

contract ExplicitElseTest is Test {
    function test_explicitElseBranches() public {
        CambrianFactory factory = new CambrianFactory();
        ExplicitElse probe = ExplicitElse(address(factory.deployExplicitElse()));
        assertTrue(probe.explicitElse(true), "explicit true branch");
        assertFalse(probe.explicitElse(false), "explicit false branch");
    }
}
