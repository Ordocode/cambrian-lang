// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

// Compiler integration probe; not a product implementation or generated artifact.
pragma solidity ^0.8.24;
import "./Invariant_Roster_explicit_roster.t.sol";

contract ExplicitRosterSetupProbe is Invariant_Roster_explicit_roster_Test {
    function test_initialized_roster_and_real_state_transition() public {
        assertTrue(_roster.member(address(0x11)));
        assertTrue(_roster.member(address(0x22)));
        assertFalse(_roster.member(address(0x44)));
        assertEq(_roster.count(), 0);
        _handler.tick();
        assertEq(_roster.count(), 1);
    }
}
