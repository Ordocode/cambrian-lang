// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

pragma solidity ^0.8.24;

import "forge-std/Test.sol";
import "../src/_p3-evaluation-order-evm_project.sol";

/// P3d (C1): strict operands left to right and exactly once; `&&` / `||`
/// lazy; send destinations and `take(n)` limits evaluated once, in order.
/// `(0, 1)` fails both operands: the left one (`1 / 0`, Panic 0x12) must win.
contract P3EvaluationOrderTest is Test {
    CambrianFactory internal factory;
    StrictProbe internal strict;
    DestinationProbe internal destination;
    Peer internal peer;
    CaptureOrder internal caller;
    IterationProbe internal iter;

    function setUp() public {
        factory = new CambrianFactory();
        strict = StrictProbe(address(factory.deployStrictProbe()));
        destination = DestinationProbe(address(factory.deployDestinationProbe()));
        peer = Peer(address(factory.deployPeer()));
        caller = CaptureOrder(address(factory.deployCaptureOrder()));
        iter = IterationProbe(address(factory.deployIterationProbe()));
    }

    function _panicIs(bytes memory data, uint256 code) internal pure {
        assertEq(keccak256(data), keccak256(abi.encodeWithSignature("Panic(uint256)", code)));
    }

    function _strict(bytes4 selector, uint256 expected) internal {
        (bool ok, bytes memory data) = address(strict).call(abi.encodeWithSelector(selector, uint256(0), uint8(1)));
        assertFalse(ok, "left failure erased");
        _panicIs(data, 0x12);
        (ok, data) = address(strict).call(abi.encodeWithSelector(selector, uint256(1), uint8(1)));
        assertFalse(ok, "later failure erased");
        _panicIs(data, 0x11);
        (ok, data) = address(strict).call(abi.encodeWithSelector(selector, uint256(1), uint8(0)));
        assertTrue(ok, "strict operands failed");
        assertEq(abi.decode(data, (uint256)), expected);
    }

    function test_P3d_binary_operands_left_to_right() public {
        _strict(StrictProbe.binary.selector, 256);
    }

    function test_P3d_call_arguments_left_to_right() public {
        _strict(StrictProbe.call_args.selector, 256);
    }

    function test_P3d_record_fields_left_to_right() public {
        _strict(StrictProbe.record_fields.selector, 256);
    }

    function test_P3d_tuple_slots_left_to_right() public {
        _strict(StrictProbe.tuple_slots.selector, 256);
    }

    function test_P3d_payload_arguments_left_to_right() public {
        _strict(StrictProbe.payload.selector, 256);
    }

    function test_P3d_std_math_arguments_left_to_right() public {
        _strict(StrictProbe.math.selector, 255);
    }

    function test_P3d_nested_operands_left_to_right() public {
        _strict(StrictProbe.nested.selector, 256);
    }

    function test_P3d_short_circuit_stays_lazy() public {
        assertTrue(strict.lazy_and(false, 1), "unselected && operand ran");
        (bool ok, bytes memory data) = address(strict).call(abi.encodeCall(StrictProbe.lazy_and, (true, 1)));
        assertFalse(ok, "selected && operand erased");
        _panicIs(data, 0x11);
        assertFalse(strict.lazy_and(true, 0));

        assertTrue(strict.lazy_or(true, 1), "unselected || operand ran");
        (ok, data) = address(strict).call(abi.encodeCall(StrictProbe.lazy_or, (false, 1)));
        assertFalse(ok, "selected || operand erased");
        _panicIs(data, 0x11);
        assertTrue(strict.lazy_or(false, 0));
    }

    /// The destination depends on `gasleft()`. Evaluated twice, the zero check
    /// and the CALL could see different addresses near the cutoff; evaluated
    /// once, every call either pays `to` or reverts with the zero-destination
    /// error, and never pays `address(0)`.
    function _pay(uint256 cutoff) internal returns (bool) {
        vm.deal(address(destination), 100);
        uint256 zeroBefore = address(0).balance;
        (bool ok, bytes memory data) = address(destination).call{gas: 200000}(
            abi.encodeCall(DestinationProbe.pay, (address(0xbeef), cutoff))
        );
        assertEq(address(0).balance, zeroBefore, "zero destination paid");
        if (!ok) {
            assertEq(
                keccak256(data),
                keccak256(abi.encodeWithSignature("Error(string)", "Cambrian EVM: zero send destination"))
            );
        }
        return ok;
    }

    function test_P3d_send_destination_once() public {
        uint256 lower;
        uint256 upper = 200000;
        assertTrue(_pay(lower) && !_pay(upper), "guard boundary");
        while (lower + 1 < upper) {
            uint256 middle = (lower + upper) / 2;
            if (_pay(middle)) lower = middle;
            else upper = middle;
        }
        assertTrue(_pay(lower) && !_pay(upper), "guard boundary retained");
    }

    function test_P3d_capture_destination_once() public {
        assertEq(caller.plain(0), 255);
        assertEq(caller.phased(0), 255);
        assertEq(caller.valued(0, 0), 255);
        (bool ok, bytes memory data) = address(caller).call(abi.encodeCall(CaptureOrder.plain, (1)));
        assertFalse(ok);
        _panicIs(data, 0x11);
    }

    function test_P3d_take_limit_once_even_on_empty_input() public {
        uint256[] memory empty = new uint256[](0);
        (bool ok, bytes memory data) = address(iter).call(abi.encodeCall(IterationProbe.take_empty, (empty, 0)));
        assertFalse(ok, "empty input skipped the limit");
        _panicIs(data, 0x12);
        assertEq(iter.take_empty(empty, 1), 0);
    }

    function test_P3d_take_stages_are_independent_and_stop_upstream() public {
        assertEq(iter.take_twice(), 3, "take stages share a counter");
        assertEq(iter.take_filtered(), 2, "take counter crosses a filter");
        assertEq(iter.take_zero(0), 0, "exhausted take ran an upstream stage");
    }

    function test_P3d_take_limit_precedes_fold_initializer() public {
        (bool ok, bytes memory data) = address(iter).call(abi.encodeCall(IterationProbe.take_before_init, (0, 1)));
        assertFalse(ok);
        _panicIs(data, 0x12);
        (ok, data) = address(iter).call(abi.encodeCall(IterationProbe.take_before_init, (1, 1)));
        assertFalse(ok);
        _panicIs(data, 0x11);
        assertEq(iter.take_before_init(1, 0), 256);
    }
}
