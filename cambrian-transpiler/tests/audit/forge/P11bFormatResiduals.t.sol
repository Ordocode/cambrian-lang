// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

pragma solidity ^0.8.24;

import "forge-std/Test.sol";
import "../src/_format-residuals-evm_project.sol";

/// `format_residuals.cam` on EVM, the reference for the Lean oracles
/// `format_residuals_oracle.lean` and `format_residuals_oracle_nat.lean`.
contract P11bFormatResidualsTest is Test {
    CambrianFactory internal factory;
    FormatProbe internal p;

    function setUp() public {
        factory = new CambrianFactory();
        p = FormatProbe(address(factory.deployFormatProbe()));
    }

    function test_F_unsigned() public view {
        assertEq(p.plain(0), "0");
        assertEq(p.plain(42), "42");
        assertEq(
            p.plain(type(uint256).max),
            "115792089237316195423570985008687907853269984665640564039457584007913129639935"
        );
        assertEq(p.around(7), "[000007] wei");
    }

    function test_F_signed() public view {
        assertEq(p.signed(-5), "x-5");
        assertEq(p.padded(-5), "-00005");
        assertEq(p.padded(0), "000000");
        assertEq(p.padded(1234567), "1234567");
        assertEq(p.suffix(-3), "-3 q");
        assertEq(p.suffix(type(int128).min), "-170141183460469231731687303715884105728 q");
        assertEq(p.spaced(-42), "[  -42]");
        assertEq(p.spaced(int64(type(int64).min)), "[-9223372036854775808]");
    }

    function test_F_many_values() public {
        assertEq(p.pair(1, -2), "1,-02");
        assertEq(p.pair(10, 123), "10,123");
        assertEq(p.text(unicode"é"), unicode"<é   |é>");
        assertEq(p.text("abcdef"), "<abcdef|abcdef>");
        assertEq(p.braces(9), "{9}");
        assertEq(p.bare(), "none");
        assertEq(p.named(3), "#3");
        p.set_name("bob");
        assertEq(p.named(3), "bob#3");
    }
}
