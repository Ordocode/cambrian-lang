// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

pragma solidity ^0.8.24;
import {Test} from "forge-std/Test.sol";
import {CambrianFactory, PrivateProbe} from "../src/_self_target_project.sol";

contract PrivateInstanceSendTest is Test {
    PrivateProbe first;
    PrivateProbe second;
    function setUp() public {
        CambrianFactory factory = new CambrianFactory();
        first = PrivateProbe(factory.deployPrivateProbe(1));
        second = PrivateProbe(factory.deployPrivateProbe(2));
        first.seed(11);
        second.seed(22);
    }
    function denied() private pure returns (bytes memory) {
        return abi.encodeWithSignature("Error(string)", "cam:self-only");
    }
    function test_same_instance_and_internal_context() public {
        assertEq(first.getSender(), address(this), "DIRECT_CALL_ORIGINAL_SENDER");
        first.sendTo(1,91);
        assertEq(first.get(),91,"PRIVATE_SELF_BODY");
        assertEq(first.getSender(),address(first),"PRIVATE_SELF_FRAME");
        assertEq(second.get(),22,"PRIVATE_SELF_OTHER_UNCHANGED");
    }
    function test_other_instance_rejected_not_redirected() public {
        vm.expectRevert(denied());first.sendTo(2,91);
        assertEq(first.get(),11,"PRIVATE_CALLER_UNCHANGED");
        assertEq(second.get(),22,"PRIVATE_RECEIVER_UNCHANGED");
    }
    function test_checked_receiver_failure_is_not_erased() public {
        uint256[] memory keys = new uint256[](0);
        vm.expectRevert(abi.encodeWithSignature("Panic(uint256)",0x32));
        first.checkedTarget(keys,0,91);
        assertEq(first.get(),11,"PRIVATE_OOB_ROLLBACK");
    }
    function test_checked_receiver_self_and_other() public {
        uint256[] memory keys = new uint256[](2);keys[0]=1;keys[1]=2;
        first.checkedTarget(keys,0,91);
        assertEq(first.get(),91,"PRIVATE_CHECKED_SELF");
        vm.expectRevert(denied());first.checkedTarget(keys,1,55);
        assertEq(first.get(),91,"PRIVATE_CHECKED_OTHER_ROLLBACK");
        assertEq(second.get(),22,"PRIVATE_CHECKED_OTHER_UNCHANGED");
    }
    function test_phased_receiver_self_and_other() public {
        first.phasedSendTo(1,91);
        assertEq(first.get(),91,"PRIVATE_PHASED_SELF");
        vm.expectRevert(denied());first.phasedSendTo(2,55);
        assertEq(first.get(),91,"PRIVATE_PHASED_OTHER_ROLLBACK");
        assertEq(second.get(),22,"PRIVATE_PHASED_OTHER_UNCHANGED");
    }
    function test_wrapper_still_rejects_unauthorized_entry() public {
        (bool ok, bytes memory data) = address(first).call(abi.encodeWithSignature("_camSelf_put(uint256)",91));
        assertFalse(ok,"PRIVATE_WRAPPER_ACCESS");assertEq(data,denied(),"PRIVATE_WRAPPER_REASON");
        assertEq(first.get(),11,"PRIVATE_WRAPPER_UNCHANGED");
    }
    function testFuzz_private_receiver(uint256 value,bool useOther) public {
        if(useOther){vm.expectRevert(denied());first.sendTo(2,value);assertEq(first.get(),11,"PRIVATE_FUZZ_DENIED");}
        else {first.sendTo(1,value);assertEq(first.get(),value,"PRIVATE_FUZZ_SELF");}
        assertEq(second.get(),22,"PRIVATE_FUZZ_OTHER_UNCHANGED");
    }
}
