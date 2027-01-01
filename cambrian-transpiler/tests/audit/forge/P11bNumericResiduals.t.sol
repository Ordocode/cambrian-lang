// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

pragma solidity ^0.8.24;

import "forge-std/Test.sol";
import "../src/_numeric-residuals-evm_project.sol";

/// `numeric_residuals.cam` on EVM, the reference for the Lean oracle
/// `numeric_residuals_oracle.lean` (`lean.numerics: overflow-panic`).
contract P11bNumericResidualsTest is Test {
    CambrianFactory internal factory;
    NumProbe internal p;

    function setUp() public {
        factory = new CambrianFactory();
        p = NumProbe(address(factory.deployNumProbe()));
    }

    function _fails(bytes memory call, uint256 code) internal {
        (bool ok, bytes memory data) = address(p).call(call);
        assertFalse(ok, "call succeeded");
        assertEq(keccak256(data), keccak256(abi.encodeWithSignature("Panic(uint256)", code)));
    }

    function test_N_checked_negation_and_casts() public {
        _fails(abi.encodeCall(NumProbe.neg, (type(int64).min)), 0x11);
        assertEq(p.neg(5), -5);
        _fails(abi.encodeCall(NumProbe.to_unsigned, (-1)), 0x11);
        assertEq(p.to_unsigned(7), 7);
        _fails(abi.encodeCall(NumProbe.to_signed, (uint64(1) << 63)), 0x11);
        assertEq(p.to_signed(5), 5);
        _fails(abi.encodeCall(NumProbe.narrow, (200)), 0x11);
        _fails(abi.encodeCall(NumProbe.narrow, (-129)), 0x11);
        assertEq(p.narrow(-100), -100);
        assertEq(p.magnitude(-5), 5);
        _fails(abi.encodeCall(NumProbe.index_of_signed, (-1)), 0x11);
        assertEq(p.index_of_signed(4), 4);
    }

    function test_N_signed_division() public {
        _fails(abi.encodeCall(NumProbe.quotient, (type(int64).min, -1)), 0x11);
        _fails(abi.encodeCall(NumProbe.quotient, (1, 0)), 0x12);
        assertEq(p.quotient(-7, 2), -3);
    }

    function test_N_usize() public {
        uint256[] memory empty = new uint256[](0);
        _fails(abi.encodeCall(NumProbe.last_index, (empty)), 0x11);
        uint256[] memory two = new uint256[](2);
        assertEq(p.last_index(two), 1);
        uint256[] memory three = new uint256[](3);
        assertEq(p.count_byte(three), 3);
    }

    function test_N_signed_ranges_and_bits() public {
        assertEq(p.signed_sum(1), -3);
        assertEq(p.signed_sum(-5), -21);
        assertEq(p.bits(-6, 3), -1870);
        assertEq(p.halve(-7), -4);
    }
}
