// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

pragma solidity ^0.8.24;

import "forge-std/Test.sol";
import "../src/_cumul_low_receive_self_stipend_project.sol";

/// Review §3.3: a `from Self(m_id)` guard on `receive` must fit the 2300-gas stipend.
contract CumulLowReceiveSelfStipendTest is Test {
    CambrianFactory internal factory;
    Gate internal gate;

    function setUp() public {
        factory = new CambrianFactory();
        gate = Gate(payable(address(factory.deployGate(7, 7))));
    }

    function test_DESIRED_LOW_selfTransferFitsStipend() public {
        vm.deal(address(gate), 1 ether);
        vm.prank(address(gate));
        payable(address(gate)).transfer(1 wei);
    }

    function test_DESIRED_LOW_strangerTransferRejected() public {
        vm.deal(address(this), 1 ether);
        (bool ok,) = address(gate).call{value: 1 wei}("");
        assertFalse(ok, "stranger receive must revert");
    }
}
