// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

pragma solidity ^0.8.24;
import "forge-std/Test.sol";
import "../src/_lean_sha256_project.sol";

// The same digests the Lean proofs state (Python hashlib over the packed bytes).
contract Sha256DigestsTest is Test {
    Digests d;

    function setUp() public {
        CambrianFactory factory = new CambrianFactory();
        d = Digests(factory.deployDigests(address(0xcc)));
    }

    function test_one() public {
        d.one(5);
        assertEq(d.m_h(), 0x96de8fc8c256fa1e1556d41af431cace7dca68707c78dd88c3acab8b17164c47);
    }

    function test_packed() public {
        d.packed(5, -3, address(0xaa), true);
        assertEq(d.m_h(), 0x842fdd81de06f5d6bec1cd83ec90e0d28ee3c04c0571a05115c21fa36daf87da);
    }

    function test_text() public {
        d.text("hi");
        assertEq(d.m_h(), 0x8f434346648f6b96df89dda901c5176b10a6d83961dd3c1ac88b59b2dc327aa4);
    }

    function test_pair() public {
        d.pair(1, 2);
        assertEq(d.m_h(), 0xd6ba9329f8932c12192b37849f772104d20048f76434a3290512d9d814e4116f);
    }

    function test_empty() public {
        d.empty();
        assertEq(d.m_h(), 0xe3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855);
    }

    function test_pureFn() public pure {
        assertEq(commit(1, 2), 0xd6ba9329f8932c12192b37849f772104d20048f76434a3290512d9d814e4116f);
    }
}
