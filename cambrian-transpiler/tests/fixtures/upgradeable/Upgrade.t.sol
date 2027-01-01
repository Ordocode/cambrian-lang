// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

pragma solidity ^0.8.24;
import "forge-std/Test.sol";
import "../src/_upgradeable_project.sol";

contract NoUuid {
    function ping() external pure returns (uint256) { return 1; }
}

contract UpgradeTest is Test {
    bytes32 constant SLOT = 0x360894a13ba1a3210667c828492db98dca3e2076cc3735a920a3ca505d382bbc;
    address constant ADMIN = address(0xad);
    CambrianFactory factory;
    Vault vault;
    Ledger ledger;

    event Upgraded(address indexed implementation);

    function setUp() public {
        factory = new CambrianFactory();
        vault = Vault(factory.deployVault(7, ADMIN));
        ledger = Ledger(factory.deployLedger(ADMIN));
    }

    function implementationOf(address proxy) internal view returns (address) {
        return address(uint160(uint256(vm.load(proxy, SLOT))));
    }

    // ---- deployment ----

    function test_deployIsAProxyAtThePredictedAddress() public view {
        assertEq(address(vault), factory.predictVault(7));
        address impl = factory.initialImplementation(keccak256("Vault"));
        assertEq(implementationOf(address(vault)), impl);
        assertTrue(impl != address(vault));
        assertEq(vault._factory(), address(factory));
        assertEq(vault.m_id(), 7);
        assertEq(vault.m_admin(), ADMIN);
        assertEq(vault.version(), 1);
    }

    function test_implementationStateStaysInTheImplementation() public view {
        Vault impl = Vault(factory.initialImplementation(keccak256("Vault")));
        assertEq(impl.m_generation(), type(uint64).max);
        assertEq(vault.m_generation(), 0);
        assertEq(impl._factory(), address(0));
    }

    function test_stateLivesInProxyStorage() public {
        vault.bump();
        vault.bump();
        assertEq(vault.m_count(), 2);
        Vault impl = Vault(factory.initialImplementation(keccak256("Vault")));
        assertEq(impl.m_count(), 0);
    }

    function test_bootstrapRunsOnce() public {
        vm.prank(address(factory));
        vm.expectRevert(bytes("throw(90004)"));
        vault.initialize(address(0xbad));
    }

    function test_implementationIsLocked() public {
        Vault impl = Vault(factory.initialImplementation(keccak256("Vault")));
        vm.expectRevert(bytes("only factory"));
        impl.initialize(address(0xbad));
        vm.expectRevert(I__CamUpgradeable.UpgradeNotProxy.selector);
        impl.__cam_bindIdentity(address(this), 1);
    }

    function test_identityIsBoundOnce() public {
        vm.prank(address(factory));
        vm.expectRevert(I__CamUpgradeable.UpgradeIdentityBound.selector);
        vault.__cam_bindIdentity(address(factory), 9);
    }

    function test_proxiableUuidOnlyOnTheImplementation() public {
        Vault impl = Vault(factory.initialImplementation(keccak256("Vault")));
        assertEq(impl.proxiableUUID(), SLOT);
        vm.expectRevert(I__CamUpgradeable.UpgradeDelegatedUUID.selector);
        vault.proxiableUUID();
    }

    // ---- attested policy ----

    function test_upgradeKeepsStateAndSwapsCode() public {
        vault.bump();
        VaultV2 v2 = new VaultV2();
        vm.expectEmit(true, false, false, false, address(vault));
        emit Upgraded(address(v2));
        vm.prank(ADMIN);
        vault.upgrade(address(v2), uint256(address(v2).codehash));
        assertEq(implementationOf(address(vault)), address(v2));
        assertEq(vault.version(), 2);
        assertEq(vault.m_count(), 1);
        assertEq(vault.m_id(), 7);
        vault.bump();
        assertEq(vault.m_count(), 3);
    }

    function test_onlyTheAuthorsGuardDecidesWhoUpgrades() public {
        VaultV2 v2 = new VaultV2();
        vm.expectRevert(Unauthorized.selector);
        vault.upgrade(address(v2), uint256(address(v2).codehash));
        vm.prank(address(factory));
        vm.expectRevert(Unauthorized.selector);
        vault.upgrade(address(v2), uint256(address(v2).codehash));
    }

    function test_codeHashMustMatch() public {
        VaultV2 v2 = new VaultV2();
        vm.prank(ADMIN);
        vm.expectRevert(
            abi.encodeWithSelector(I__CamUpgradeable.UpgradeCodeHashMismatch.selector, bytes32(uint256(1)), address(v2).codehash)
        );
        vault.upgrade(address(v2), 1);
    }

    function test_incompatibleStorageIsRefused() public {
        VaultWide wide = new VaultWide();
        bytes32 current = vault.camStorageSchema();
        bytes32 candidate = wide.camStorageSchema();
        vm.prank(ADMIN);
        vm.expectRevert(
            abi.encodeWithSelector(I__CamUpgradeable.UpgradeIncompatibleStorage.selector, current, candidate)
        );
        vault.upgrade(address(wide), uint256(address(wide).codehash));
        assertEq(implementationOf(address(vault)), factory.initialImplementation(keccak256("Vault")));
    }

    function test_schemaIgnoresCodeButNotLayout() public {
        VaultV2 v2 = new VaultV2();
        VaultWide wide = new VaultWide();
        assertEq(vault.camStorageSchema(), v2.camStorageSchema());
        assertTrue(vault.camStorageSchema() != wide.camStorageSchema());
    }

    function test_targetWithoutCodeOrUuidIsRefused() public {
        vm.startPrank(ADMIN);
        vm.expectRevert(abi.encodeWithSelector(I__CamUpgradeable.UpgradeInvalidTarget.selector, address(0xbeef)));
        vault.upgrade(address(0xbeef), 0);
        NoUuid plain = new NoUuid();
        vm.expectRevert(abi.encodeWithSelector(I__CamUpgradeable.UpgradeInvalidTarget.selector, address(plain)));
        vault.upgrade(address(plain), uint256(address(plain).codehash));
        vm.stopPrank();
    }

    function test_upgradeRunsOnlyThroughTheProxy() public {
        Vault impl = Vault(factory.initialImplementation(keccak256("Vault")));
        VaultV2 v2 = new VaultV2();
        vm.prank(ADMIN);
        vm.expectRevert(I__CamUpgradeable.UpgradeNotProxy.selector);
        impl.upgrade(address(v2), uint256(address(v2).codehash));
    }

    // ---- ERC-1822 policy ----

    function test_upgradeToAndCallMigrates() public {
        ledger.add(5);
        LedgerV2 v2 = new LedgerV2();
        vm.expectEmit(true, false, false, false, address(ledger));
        emit Upgraded(address(v2));
        vm.prank(ADMIN);
        ledger.upgrade(address(v2), abi.encodeCall(LedgerV2.migrate, (3)));
        assertEq(implementationOf(address(ledger)), address(v2));
        assertEq(ledger.m_total(), 15);
    }

    function test_upgradeToAndCallWithoutData() public {
        LedgerV2 v2 = new LedgerV2();
        vm.prank(ADMIN);
        ledger.upgrade(address(v2), "");
        LedgerV2(address(ledger)).migrate(2);
        assertEq(ledger.m_total(), 0);
    }

    function test_failedMigrationRevertsTheUpgrade() public {
        LedgerV2 v2 = new LedgerV2();
        address before = implementationOf(address(ledger));
        vm.prank(ADMIN);
        vm.expectRevert(LedgerV2.MigrationRefused.selector);
        ledger.upgrade(address(v2), abi.encodeCall(LedgerV2.migrate, (0)));
        assertEq(implementationOf(address(ledger)), before);
    }

    function test_erc1822TargetNeedsTheUuid() public {
        NoUuid plain = new NoUuid();
        vm.prank(ADMIN);
        vm.expectRevert(abi.encodeWithSelector(I__CamUpgradeable.UpgradeInvalidTarget.selector, address(plain)));
        ledger.upgrade(address(plain), "");
    }

    function test_initializeIsAnOrdinaryRouteUnderErc1822() public {
        ledger.initialize(42);
        assertEq(ledger.m_total(), 42);
        vm.prank(address(factory));
        vm.expectRevert(bytes("throw(90004)"));
        ledger.__cam_bootstrap(ADMIN);
    }
}
