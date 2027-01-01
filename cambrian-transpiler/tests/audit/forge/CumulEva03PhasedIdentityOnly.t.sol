// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

pragma solidity ^0.8.24;

import "forge-std/Test.sol";
import "../src/_cumul_eva03_phased_identity_only_project.sol";

/// PoC EVA-03 (identity-only): phased ctor actions must not be dropped.
contract CumulEva03PhasedIdentityOnlyPoCTest is Test {
    CambrianFactory internal factory;

    function setUp() public {
        factory = new CambrianFactory();
    }

    function test_DESIRED_EVA03_phasedIdentityOnlyCtorRunsActions() public {
        ParentPhased p = ParentPhased(address(factory.deployParentPhased()));
        assertEq(p.getN(), 1, "EVA-03: boot phase transform");
        assertGt(factory.predictChild(42).code.length, 0, "EVA-03: boot phase deploy Child(42)");
    }
}
