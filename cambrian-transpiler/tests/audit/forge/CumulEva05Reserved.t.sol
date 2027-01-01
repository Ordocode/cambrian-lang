// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

pragma solidity ^0.8.24;

import "forge-std/Test.sol";
import "../src/_cumul_eva05_init_reserved_name_project.sol";

/// EVA-05: factory must mangle reserved ctor param `after` in initialize() call sites.
contract CumulEva05ReservedPoCTest is Test {
    CambrianFactory internal factory;

    function setUp() public {
        factory = new CambrianFactory();
    }

    function test_DESIRED_EVA05_factoryManglesReservedCtorParam() public {
        Reserved r = Reserved(address(factory.deployReserved(7)));
        assertEq(r.m_v(), 7, "EVA-05: init param after must bind via _after");
    }
}
