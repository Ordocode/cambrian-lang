// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

pragma solidity ^0.8.24;

import "forge-std/Test.sol";
import "../src/_iteration-residuals-evm_project.sol";

contract ExtMock {
    uint256 public got;

    function ping(uint256 x) external payable {
        got = msg.value * 10 + x;
    }
}

/// `iteration_residuals.cam` on EVM, the reference for the Lean oracle
/// `iteration_residuals_oracle.lean` (`lean.numerics: overflow-panic`).
contract P11bIterationResidualsTest is Test {
    CambrianFactory internal factory;
    IterProbe internal p;

    function setUp() public {
        factory = new CambrianFactory();
        p = IterProbe(address(factory.deployIterProbe()));
    }

    function _fails(bytes memory call, uint256 code) internal {
        (bool ok, bytes memory data) = address(p).call(call);
        assertFalse(ok, "call succeeded");
        assertEq(keccak256(data), keccak256(abi.encodeWithSignature("Panic(uint256)", code)));
    }

    function test_I_key_order_after_remove() public {
        p.put(3, 1);
        p.put(1, 2);
        p.put(2, 3);
        assertEq(p.first_key(), 3);
        uint64[] memory ks = p.key_list();
        assertEq(ks.length, 3);
        assertEq(ks[0], 3);
        assertEq(ks[1], 1);
        assertEq(ks[2], 2);
        p.drop(3);
        ks = p.key_list();
        assertEq(ks.length, 2);
        assertEq(ks[0], 2);
        assertEq(ks[1], 1);
        assertEq(p.first_key(), 2);
        assertEq(p.key_count(), 2);
        assertEq(p.value_digits(), 32);
        assertEq(p.entry_digits(), 2312);
    }

    function test_I_stages_that_can_fail() public {
        uint256[] memory xs = new uint256[](3);
        (xs[0], xs[1], xs[2]) = (10, 20, 30);
        assertEq(p.enum_div(xs, 10), 306);
        (xs[0], xs[1], xs[2]) = (1, 5, 7);
        assertEq(p.take_filter(xs, 2), 5);
        uint256[] memory one = new uint256[](1);
        one[0] = 10;
        _fails(abi.encodeCall(IterProbe.enum_div, (one, 0)), 0x12);
        one[0] = 1;
        _fails(abi.encodeCall(IterProbe.take_filter, (one, 0)), 0x12);
    }

    function test_I_hashes() public view {
        assertTrue(p.pair_hash(9));
        assertEq(p.named_hash(7, "ab"), uint256(keccak256(abi.encode(uint256(0x20), uint256(7), uint256(0x40), uint256(2), bytes32("ab")))));
        assertEq(p.named_hash(7, "ab"), 0x8896142a47b3678e42694b5fd2c19c1eeaec6dfc111097b8179dd48ea47fd160);
        assertEq(p.bytes_hash(), uint256(keccak256(abi.encode(bytes(hex"6162")))));
        assertEq(p.bytes_hash(), 0x345c3a11f7cbb63fb2924ada72ed50a6a0a4a061e22edd16c2fc93075759af74);
    }

    function test_I_extern_send_with_value() public {
        ExtMock ext = new ExtMock();
        p.pay{value: 1}(address(ext));
        assertEq(ext.got(), 11);
        assertEq(address(ext).balance, 1);
    }
}
