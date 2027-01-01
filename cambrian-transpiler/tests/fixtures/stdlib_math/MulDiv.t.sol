// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only
pragma solidity ^0.8.24;

import {Test} from "forge-std/Test.sol";
import {MathProbe, CambrianFactory} from "../src/_stdlib-math_project.sol";

/// `mul_div` / `mul_div_up` of stdlib/math.cam against their definition: with
/// `r = mulmod(a, b, c)`, the quotient satisfies `q * c + r == a * b` over
/// 512 bits. Failures are panics: 0x12 for `c == 0`, 0x11 for a result above
/// `uint256`.
contract MulDivTest is Test {
    uint256 constant MAX = type(uint256).max;
    MathProbe probe;

    function setUp() public {
        probe = MathProbe(new CambrianFactory().deployMathProbe());
    }

    /// High word of `x * y`, from 128-bit limbs.
    function high(uint256 x, uint256 y) internal pure returns (uint256) {
        uint256 m = type(uint128).max;
        uint256 lh = (x & m) * (y >> 128);
        uint256 hl = (x >> 128) * (y & m);
        uint256 mid = (((x & m) * (y & m)) >> 128) + (lh & m) + (hl & m);
        return (x >> 128) * (y >> 128) + (lh >> 128) + (hl >> 128) + (mid >> 128);
    }

    function low(uint256 x, uint256 y) internal pure returns (uint256 z) {
        unchecked { z = x * y; }
    }

    function call(bytes4 route, uint256 a, uint256 b, uint256 c) internal view returns (bool, bytes memory) {
        return address(probe).staticcall(abi.encodeWithSelector(route, a, b, c));
    }

    function assertPanic(bool ok, bytes memory out, uint256 code) internal pure {
        assertFalse(ok);
        assertEq(out, abi.encodeWithSignature("Panic(uint256)", code));
    }

    function check(uint256 a, uint256 b, uint256 c) internal view {
        (bool ok, bytes memory out) = call(MathProbe.down.selector, a, b, c);
        (bool okUp, bytes memory outUp) = call(MathProbe.up.selector, a, b, c);
        if (c == 0 || high(a, b) >= c) {
            uint256 code = c == 0 ? 0x12 : 0x11;
            assertPanic(ok, out, code);
            assertPanic(okUp, outUp, code);
            return;
        }
        assertTrue(ok);
        uint256 q = abi.decode(out, (uint256));
        uint256 r = mulmod(a, b, c);
        uint256 lo = low(q, c);
        uint256 sum;
        unchecked { sum = lo + r; }
        assertEq(sum, low(a, b));
        assertEq(high(q, c) + (sum < lo ? 1 : 0), high(a, b));
        if (r != 0 && q == MAX) {
            assertPanic(okUp, outUp, 0x11);
        } else {
            assertTrue(okUp);
            assertEq(abi.decode(outUp, (uint256)), r == 0 ? q : q + 1);
        }
    }

    function test_edges() public view {
        uint256[9] memory e = [uint256(0), 1, 3, 2 ** 128 - 1, 2 ** 128, 2 ** 255 - 1, 2 ** 255 + 1, MAX - 1, MAX];
        for (uint256 i; i < 9; i++) {
            for (uint256 j; j < 9; j++) {
                for (uint256 k; k < 9; k++) check(e[i], e[j], e[k]);
            }
        }
    }

    function test_known_values() public view {
        assertEq(probe.down(MAX, MAX, MAX), MAX);
        assertEq(probe.down(2 ** 255, 6, 2 ** 254 + 1), 11);
        assertEq(probe.up(2 ** 255, 6, 2 ** 254 + 1), 12);
        // The quotient is MAX with remainder 1, so only the ceiling overflows.
        assertEq(probe.down(MAX - 1, MAX - 1, MAX - 2), MAX);
        (bool ok, bytes memory out) = call(MathProbe.up.selector, MAX - 1, MAX - 1, MAX - 2);
        assertPanic(ok, out, 0x11);
    }

    function testFuzz_any(uint256 a, uint256 b, uint256 c) public view {
        check(a, b, c);
    }

    /// A product above 256 bits whose quotient fits.
    function testFuzz_wide(uint256 a, uint256 b, uint256 c) public view {
        a |= 1 << 255;
        b |= 1 << 128;
        check(a, b, bound(c, high(a, b) + 1, MAX));
    }
}
