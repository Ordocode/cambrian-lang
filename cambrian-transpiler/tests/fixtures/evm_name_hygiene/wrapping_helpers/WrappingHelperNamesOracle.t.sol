// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

// Ported from cambrian-hardening `tests/solidity_wrapping_helper_hygiene.rs` (oracle unchanged).
pragma solidity ^0.8.24;
import {Probe,WrapMatrix,CambrianFactory} from "../src/_wrapping_helpers_project.sol";
contract WrappingHelperNamesOracle {
    function deploy() private returns (WrapMatrix) {
        CambrianFactory factory = new CambrianFactory();
        return WrapMatrix(factory.deployWrapMatrix());
    }
    function testOriginalSourceRetainsWrappingAndAuthoredMeaning() public {
        CambrianFactory factory = new CambrianFactory();
        Probe original = Probe(factory.deployProbe());
        require(original.wrap(type(uint256).max, 1) == 0, "original wrap modulo 256 bits");
        require(original.authored(11, 3) == 21, "authored add remains source-defined");
    }
    function testAllThreeWrappingOperationsKeepTheirBoundaryValues() public {
        WrapMatrix probe = deploy();
        require(probe.add(type(uint256).max, 1) == 0, "wrapping add boundary");
        require(probe.subtract(0, 1) == type(uint256).max, "wrapping subtract boundary");
        require(probe.multiply((uint256(1) << 255) + 1, 2) == 2, "wrapping multiply boundary");
    }
    function testIntegerCarriersRetainTheirOwnWidths() public {
        WrapMatrix probe = deploy();
        require(probe.smallAdd(type(uint64).max, 1) == 0, "u64 wraps before enclosing result");
        require(probe.add(type(uint64).max, 1) == uint256(1) << 64, "U256 does not wrap at u64");
        require(probe.signedAdd(127, 1) == -128, "i8 positive boundary");
        require(probe.signedAdd(-128, -1) == 127, "i8 negative boundary");
        require(probe.authoredSmallAdd(11, 3) == 23, "authored u64 helper retains meaning");
        require(probe.authoredSignedAdd(3, 4) == 17, "authored i8 helper retains meaning");
    }
    function testAuthoredSubtractionAndMultiplicationAreNotHelpers() public {
        WrapMatrix probe = deploy();
        require(probe.authoredSubtract(11, 3) == 77, "authored subtraction remains source-defined");
        require(probe.authoredMultiply(11, 3) == 99, "authored multiplication remains source-defined");
    }
    function testHoistedMemberUpdatesUseTheSameSelectedRoles() public {
        WrapMatrix probe = deploy();
        probe.store(type(uint256).max, 1);
        (uint256 sum, uint256 difference, uint256 product) = probe.stored();
        require(sum == 0 && difference == type(uint256).max - 1 && product == type(uint256).max, "member max boundary");
        probe.store(0, 1);
        (sum, difference, product) = probe.stored();
        require(sum == 1 && difference == type(uint256).max && product == 0, "member zero boundary");
        probe.store((uint256(1) << 255) + 1, 2);
        (sum, difference, product) = probe.stored();
        require(sum == (uint256(1) << 255) + 3 && difference == (uint256(1) << 255) - 1 && product == 2, "member multiplication boundary");
    }
    function checkedPanic(WrapMatrix probe, bytes memory input) private {
        (bool success, bytes memory data) = address(probe).call(input);
        require(!success, "ordinary arithmetic still rejects overflow");
        require(keccak256(data) == keccak256(abi.encodeWithSignature("Panic(uint256)", uint256(0x11))), "ordinary arithmetic preserves panic11");
    }
    function testCheckedPureAndOrdinaryArithmeticKeepDistinctProtocols() public {
        WrapMatrix probe = deploy();
        require(probe.pureAdd(type(uint256).max, 1) == 0, "checked pure wrapping stays inline and wraps");
        checkedPanic(probe, abi.encodeCall(WrapMatrix.checkedAdd, (type(uint256).max, uint256(1))));
        checkedPanic(probe, abi.encodeCall(WrapMatrix.checkedSubtract, (uint256(0), uint256(1))));
        checkedPanic(probe, abi.encodeCall(WrapMatrix.checkedMultiply, (type(uint256).max, uint256(2))));
    }
}
