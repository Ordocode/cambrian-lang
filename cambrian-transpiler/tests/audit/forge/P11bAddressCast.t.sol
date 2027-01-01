// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

pragma solidity ^0.8.24;

import "forge-std/Test.sol";
import "../src/_address-cast-evm_project.sol";

/// `address_cast.cam` on EVM (C37 / C49), the reference for the Lean oracle
/// `address_cast_oracle.lean`.
contract P11bAddressCastTest is Test {
    CambrianFactory internal factory;
    Token internal tok;
    Vault internal vault;

    function setUp() public {
        factory = new CambrianFactory();
        tok = Token(address(factory.deployToken()));
        vault = Vault(address(factory.deployVault(address(tok))));
    }

    function test_AC_cast_keeps_the_address() public view {
        assertEq(vault.asset(), address(tok));
    }

    function test_AC_send_through_the_interface() public view {
        assertEq(vault.held(), 77);
    }
}
