// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

pragma solidity ^0.8.24;
import "forge-std/Test.sol";
import "../src/_encode_call_project.sol";

// Each expected value is `cast calldata` output for the same signature and
// arguments, built outside Solidity.
contract EncodeCallTest is Test {
    Calls c;

    function setUp() public {
        CambrianFactory factory = new CambrianFactory();
        c = Calls(factory.deployCalls(address(0xcc)));
    }

    function test_bareSelector() public {
        c.bare(0xa9059cbb);
        assertEq(c.m_data(), hex"a9059cbb");
    }

    function test_scalarWords() public {
        c.scalars(5, -3, address(0xaa), true);
        assertEq(c.m_data(), hex"010203040000000000000000000000000000000000000000000000000000000000000005fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd00000000000000000000000000000000000000000000000000000000000000aa0000000000000000000000000000000000000000000000000000000000000001");
    }

    function test_staticRecordFromPureFn() public {
        c.transfer(Transfer(address(0xbb), 7));
        bytes memory expected = hex"a9059cbb00000000000000000000000000000000000000000000000000000000000000bb0000000000000000000000000000000000000000000000000000000000000007";
        assertEq(c.m_data(), expected);
        assertEq(transferData(Transfer(address(0xbb), 7)), expected);
    }

    function test_dynamicRecordAndVector() public {
        uint64[] memory xs = new uint64[](2);
        xs[0] = 1;
        xs[1] = 2;
        c.named(Named(3, "lbl"), xs);
        assertEq(c.m_data(), hex"deadbeef000000000000000000000000000000000000000000000000000000000000006000000000000000000000000000000000000000000000000000000000000000e000000000000000000000000000000000000000000000000000000000000000cc0000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000036c626c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000002");
    }

    function test_untypedLiteralSelector() public {
        c.literal();
        assertEq(c.m_data(), hex"1122334400000000000000000000000000000000000000000000000000000000000000cc");
    }
}
