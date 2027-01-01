// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

pragma solidity ^0.8.24;

import "forge-std/Test.sol";
import "../src/_evaluation-order-routes-evm_project.sol";

/// C1 with the failing operands written in routes (`evaluation_order_routes.cam`),
/// the EVM side of the Lean oracle `evaluation_order_routes_oracle.lean`.
contract P11bEvaluationOrderRoutesTest is Test {
    CambrianFactory internal factory;
    StrictProbe internal strict;
    IterationProbe internal iter;

    function setUp() public {
        factory = new CambrianFactory();
        strict = StrictProbe(address(factory.deployStrictProbe()));
        iter = IterationProbe(address(factory.deployIterationProbe()));
    }

    function _panicIs(bytes memory data, uint256 code) internal pure {
        assertEq(keccak256(data), keccak256(abi.encodeWithSignature("Panic(uint256)", code)));
    }

    function _fails(address target, bytes memory call, uint256 code) internal {
        (bool ok, bytes memory data) = target.call(call);
        assertFalse(ok, "call succeeded");
        _panicIs(data, code);
    }

    function _strict(bytes4 selector, uint256 expected) internal {
        _fails(address(strict), abi.encodeWithSelector(selector, uint256(0), uint8(1)), 0x12);
        _fails(address(strict), abi.encodeWithSelector(selector, uint256(1), uint8(1)), 0x11);
        (bool ok, bytes memory data) = address(strict).call(abi.encodeWithSelector(selector, uint256(1), uint8(0)));
        assertTrue(ok, "strict operands failed");
        assertEq(abi.decode(data, (uint256)), expected);
    }

    function test_C1_strict_operands_left_to_right() public {
        _strict(StrictProbe.binary.selector, 256);
        _strict(StrictProbe.record_fields.selector, 256);
        _strict(StrictProbe.tuple_slots.selector, 256);
        _strict(StrictProbe.payload.selector, 256);
        _strict(StrictProbe.math.selector, 255);
    }

    function test_C1_short_circuit_stays_lazy() public {
        assertTrue(strict.lazy_and(false, 1));
        _fails(address(strict), abi.encodeCall(StrictProbe.lazy_and, (true, 1)), 0x11);
        assertFalse(strict.lazy_and(true, 0));
        assertTrue(strict.lazy_or(true, 1));
        _fails(address(strict), abi.encodeCall(StrictProbe.lazy_or, (false, 1)), 0x11);
        assertTrue(strict.lazy_or(false, 0));
    }

    function test_C1_take_limits() public {
        uint256[] memory empty = new uint256[](0);
        _fails(address(iter), abi.encodeCall(IterationProbe.take_empty, (empty, 0)), 0x12);
        assertEq(iter.take_empty(empty, 1), 0);
        assertEq(iter.take_zero(0), 0);
        assertEq(iter.take_twice(), 3);
        assertEq(iter.take_filtered(), 2);
        _fails(address(iter), abi.encodeCall(IterationProbe.take_before_init, (0, 1)), 0x12);
        _fails(address(iter), abi.encodeCall(IterationProbe.take_before_init, (1, 1)), 0x11);
        assertEq(iter.take_before_init(1, 0), 256);
    }

    function test_C1_stages_run_per_element() public {
        _fails(address(iter), abi.encodeCall(IterationProbe.element_order, (type(uint256).max)), 0x11);
        _fails(address(iter), abi.encodeCall(IterationProbe.element_order, (0)), 0x12);
    }
}
