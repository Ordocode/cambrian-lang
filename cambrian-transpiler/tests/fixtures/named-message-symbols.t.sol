// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

pragma solidity ^0.8.24;
import {Test} from "forge-std/Test.sol";
import {InstanceProbe, CambrianFactory} from "../src/_self_target_project.sol";

contract NamedMessageSymbolsTest is Test {
    InstanceProbe a;
    InstanceProbe b;
    function setUp() public {
        CambrianFactory factory = new CambrianFactory();
        a = InstanceProbe(factory.deployInstanceProbe(1));
        b = InstanceProbe(factory.deployInstanceProbe(2));
        require(address(a) != address(b), "ORACLE_DISTINCT_INSTANCES");
        a.put(11);
        b.put(22);
    }
    function test_send_uses_selected_instance() public {
        a.sendTo(2, 91);
        require(a._after() == 11, "SOURCE_INSTANCE_MUST_NOT_BE_WRITTEN");
        require(b._after() == 91, "DESTINATION_INSTANCE_MUST_BE_WRITTEN");
    }
    function test_capture_uses_selected_instance() public {
        require(a.capture(2) == 22, "CAPTURE_DESTINATION_INSTANCE");
    }
    function test_phased_capture_uses_selected_instance() public {
        require(a.phasedCapture(2) == 22, "PHASED_CAPTURE_DESTINATION_INSTANCE");
    }
    function test_same_identity_still_calls_current_instance() public {
        a.sendTo(1, 91);
        require(a._after() == 91 && b._after() == 22, "EXPLICIT_CURRENT_IDENTITY");
        require(a.capture(1) == 91 && a.phasedCapture(1) == 91, "CURRENT_IDENTITY_CAPTURE");
    }
    function test_receiver_failure_precedes_any_write() public {
        uint256[] memory keys = new uint256[](0);
        vm.expectRevert(abi.encodeWithSignature("Panic(uint256)", 0x32));
        a.checkedTarget(keys, 0, 91);
        require(a._after() == 11 && b._after() == 22, "RECEIVER_FAILURE_ROLLBACK");
    }
    function test_checked_receiver_uses_selected_instance() public {
        uint256[] memory keys = new uint256[](1); keys[0] = 2;
        a.checkedTarget(keys, 0, 91);
        require(a._after() == 11 && b._after() == 91, "CHECKED_RECEIVER_DESTINATION");
    }
    function testFuzz_receiver_identity_and_values(uint256 value, bool same) public {
        uint256 destination = same ? 1 : 2;
        a.sendTo(destination, value);
        require(a._after() == (same ? value : 11), "FUZZ_CALLER_STORAGE");
        require(b._after() == (same ? 22 : value), "FUZZ_TARGET_STORAGE");
        require(a.capture(destination) == value, "FUZZ_CAPTURE");
        require(a.phasedCapture(destination) == value, "FUZZ_PHASED_CAPTURE");
    }
}
