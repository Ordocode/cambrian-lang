// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

pragma solidity ^0.8.24;

import "forge-std/Test.sol";
import "../src/_cumul_eva2_09_return_paths_ok_project.sol";

/// PoC EVA2-09 (negative side): statement `if` without `else` is a guard.
/// The untaken branch must fall through, not revert.
contract CumulEva2_09ReturnPathsPoCTest is Test {
    CambrianFactory internal factory;
    ReturnPaths internal sut;

    function setUp() public {
        factory = new CambrianFactory();
        sut = ReturnPaths(address(factory.deployReturnPaths()));
    }

    function test_DESIRED_EVA2_09_guardFalseFallsThrough() public {
        sut.bump(5);
        assertEq(sut.m_c(), 5, "EVA2-09: guard not taken must commit the transform");
    }

    function test_DESIRED_EVA2_09_guardTrueThrows() public {
        vm.expectRevert(bytes("throw(7)"));
        sut.bump(11);
    }

    function test_DESIRED_EVA2_09_guardThenReturn() public {
        assertEq(sut.guardThenReturn(5), 5, "EVA2-09: guard not taken must reach return");
        vm.expectRevert(bytes("throw(7)"));
        sut.guardThenReturn(11);
    }

    function test_DESIRED_EVA2_09_ifElseBothReturn() public view {
        assertEq(sut.both(true), 1);
        assertEq(sut.both(false), 2);
    }

    function test_DESIRED_EVA2_09_elseIfChainAllReturn() public view {
        assertEq(sut.elseIfAll(true, false), 1);
        assertEq(sut.elseIfAll(false, true), 2);
        assertEq(sut.elseIfAll(false, false), 3);
    }

    function test_DESIRED_EVA2_09_throwInElse() public {
        assertEq(sut.throwElse(true), 1);
        vm.expectRevert(bytes("throw(9)"));
        sut.throwElse(false);
    }
}
