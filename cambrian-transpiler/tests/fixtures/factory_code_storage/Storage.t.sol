// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

pragma solidity ^0.8.24;
import "forge-std/Test.sol";
import "../src/_factory_code_storage_project.sol";

contract FactoryCodeStorageTest is Test {
    CambrianFactory factory;
    address[] pages;
    uint256 deploymentGas;
    function setUp() public {
        vm.deal(address(this),10 ether); vm.recordLogs();
        uint256 beforeGas = gasleft(); factory = new CambrianFactory();
        deploymentGas = beforeGas - gasleft();
        Vm.Log[] memory logs = vm.getRecordedLogs();
        for (uint256 i; i < logs.length; ++i) {
            if (logs[i].topics[0] == keccak256("CreationCodeStored(bytes32,uint256,address,uint256)") &&
                logs[i].topics[1] == keccak256("LargeInit")) {
                assertEq(logs[i].emitter,address(factory));
                assertEq(uint256(logs[i].topics[2]),pages.length);
                pages.push(address(uint160(uint256(logs[i].topics[3]))));
            }
        }
    }
    function test_actualFactoryReassemblesMultiplePagesByteForByte() public {
        assertGe(pages.length,2); uint256 length;
        for (uint256 i; i < pages.length; ++i) {
            assertLe(pages[i].code.length,24576); assertEq(uint8(pages[i].code[0]),0);
            length += pages[i].code.length-1;
        }
        bytes memory joined = new bytes(length); uint256 offset;
        for (uint256 i; i < pages.length; ++i) {
            address page = pages[i]; uint256 payload = page.code.length-1;
            assembly { extcodecopy(page,add(add(joined,32),offset),1,payload) }
            offset += payload;
        }
        assertEq(joined,type(LargeInit).creationCode);
        address predicted = address(uint160(uint256(keccak256(abi.encodePacked(bytes1(0xff),
            address(factory),bytes32(0),keccak256(bytes.concat(joined,abi.encode(address(factory),uint256(1)))))))));
        assertEq(factory.predictLargeInit(1),predicted);
        uint256 beforeGas = gasleft(); address deployed = factory.deployLargeInit(1);
        assertLt(beforeGas-gasleft(),30_000_000);
        assertEq(deployed,predicted); assertLe(deployed.code.length,24576);
        assertEq(bytes(LargeInit(deployed).memo()).length,24624);
    }
    function test_rootFactoryValueFlowsOnlyToTheSelectedInstance() public {
        LargeInit instance = LargeInit(factory.deployLargeInit{value:7}(2));
        assertEq(instance.constructorValue(),7);
        assertEq(address(instance).balance,7); assertEq(address(factory).balance,0);
        for (uint256 i; i < pages.length; ++i) assertEq(pages[i].balance,0);
    }
    function test_nestedInitializationFailureRollsBackRegistrationAndCanRetry() public {
        LargeInit parent = LargeInit(factory.deployLargeInit(3));
        address target = factory.predictStorageChild(9);
        vm.expectRevert(bytes("throw(777)")); parent.spawnChild(9,0);
        assertEq(target.code.length,0); assertFalse(factory.isDeployed(target));
        parent.spawnChild(9,42);
        assertEq(StorageChild(target).value(),42); assertTrue(factory.isDeployed(target));
        vm.expectRevert(bytes("throw(90002)")); parent.spawnChild(9,43);
        assertEq(StorageChild(target).value(),42);
    }
    function test_factoryAndPageStorageHaveNoRelaxedLimit() public view {
        assertLe(address(factory).code.length,24576);
        assertLe(type(CambrianFactory).creationCode.length,49152);
        assertLt(deploymentGas,30_000_000);
        for (uint256 i; i < pages.length; ++i) assertLe(pages[i].code.length,24576);
    }
    function test_unregisteredCallerCannotUseStoredCodeToDeploy() public {
        vm.prank(address(0x99)); vm.expectRevert(); factory.deployStorageChild(1,42);
        assertFalse(factory.isDeployed(factory.predictStorageChild(1)));
    }
}
