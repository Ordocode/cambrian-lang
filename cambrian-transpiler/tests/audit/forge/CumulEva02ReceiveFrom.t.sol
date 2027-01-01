// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

pragma solidity ^0.8.24;

import "forge-std/Test.sol";
import "../src/_cumul_eva02_receive_from_project.sol";

/// EVA-02: receive `from` check must reject non-matching sender.
contract CumulEva02ReceiveFromPoCTest is Test {
    CambrianFactory internal factory;
    Gate internal gate;
    address internal stranger;

    function setUp() public {
        factory = new CambrianFactory();
        stranger = address(uint160(uint256(0x0000000000000000000000000000000000000000000000000000000000000bad)));
        gate = Gate(payable(address(factory.deployGate(7, 7))));
        assertEq(gate.m_id(), 7);
    }

    function test_DESIRED_EVA02_strangerReceiveRejected() public {
        vm.deal(stranger, 1 ether);
        vm.prank(stranger);
        (bool ok,) = address(gate).call{value: 1 wei}("");
        assertFalse(ok, "EVA-02: stranger receive must revert");
        assertEq(gate.m_hits(), 0, "EVA-02: hits must not increment");
    }

    function test_DESIRED_EVA02_legitSenderAccepted() public {
        // `from Gate(m_id)` lowers to msg.sender == predictGate(m_id) == this instance.
        vm.deal(address(gate), 1 ether);
        vm.prank(address(gate));
        (bool ok,) = address(gate).call{value: 1 wei}("");
        assertTrue(ok, "EVA-02: matching sender receive must succeed");
        assertEq(gate.m_hits(), 1, "EVA-02: hits must increment");
    }
}
