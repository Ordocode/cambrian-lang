// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

pragma solidity ^0.8.24;

import "forge-std/Test.sol";
import "../src/_cumul_eva03_phased_ctor_empty_project.sol";

/// PoC EVA-03: phased constructor body must run member transforms.
contract CumulEva03PhasedCtorPoCTest is Test {
    CambrianFactory internal factory;
    PhasedCtor internal sut;

    function setUp() public {
        factory = new CambrianFactory();
        sut = PhasedCtor(address(factory.deployPhasedCtor()));
    }

    function test_DESIRED_EVA03_phasedCtorRunsMemberTransforms() public view {
        assertEq(sut.m_count(), 1, "EVA-03: phased ctor boot phase must apply member transforms");
    }
}
