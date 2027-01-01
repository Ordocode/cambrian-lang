// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

pragma solidity ^0.8.24;
import "../src/_map-discard_project.sol";

contract MapDiscardOracle {
    function deployed() private returns(MapDiscard sut) {
        sut=MapDiscard(payable((new CambrianFactory()).deployMapDiscard()));
        sut.write(1,11);
    }
    function panic(MapDiscard sut,bytes memory callData,uint256 code,string memory reason) private {
        (bool ok,bytes memory failure)=address(sut).call(callData);
        require(!ok,reason);
        require(keccak256(failure)==keccak256(abi.encodeWithSignature("Panic(uint256)",code)),"exact source panic");
        require(sut.read()==11,"discarded failure must not commit mapping writes");
    }
    function test_discarded_division_must_fail_before_write() public {
        MapDiscard sut=deployed();
        panic(sut,abi.encodeCall(sut.write,(0,99)),0x12,"discarded division was erased");
        sut.write(1,99); require(sut.read()==99,"successful write control");
    }
    function test_discarded_call_must_fail_before_remove() public {
        MapDiscard sut=deployed();
        panic(sut,abi.encodeCall(sut.erase,(0)),0x12,"discarded call was erased");
        sut.erase(1); require(sut.read()==0,"successful remove control");
    }
    function test_lexical_prefix_and_update() public {
        MapDiscard sut=deployed();
        panic(sut,abi.encodeCall(sut.lexical,(0,99)),0x12,"lexical discard was erased");
        sut.lexical(1,99); require(sut.read()==99,"successful update control");
    }
    function test_initializer_setup_and_residual_order() public {
        MapDiscard sut=deployed();
        panic(sut,abi.encodeCall(sut.prepared,(0,256)),0x12,"prepared discard was erased");
        panic(sut,abi.encodeCall(sut.prepared,(1,256)),0x11,"discarded setup was erased");
        sut.prepared(1,7); require(sut.read()==7,"successful prepared control");
    }
    function test_unselected_branch_stays_lazy() public {
        MapDiscard sut=deployed();
        sut.conditional(false,0,99); require(sut.read()==11,"unselected branch");
        panic(sut,abi.encodeCall(sut.conditional,(true,0,99)),0x12,"conditional discard was erased");
        sut.conditional(true,1,99); require(sut.read()==99,"selected branch control");
    }
    function test_discard_precedes_body_failure() public {
        MapDiscard sut=deployed();
        panic(sut,abi.encodeCall(sut.ordered,(0,256)),0x12,"discarded first failure was erased");
        panic(sut,abi.encodeCall(sut.ordered,(1,256)),0x11,"body narrowing must still fail");
        sut.ordered(1,7); require(sut.read()==7,"successful ordered control");
    }
    function test_conditional_result_slot_keeps_width_and_laziness() public {
        MapDiscard sut=deployed();
        panic(sut,abi.encodeCall(sut.conditionalValue,(true,256,7)),0x11,"selected narrowing was erased");
        panic(sut,abi.encodeCall(sut.conditionalValue,(false,7,256)),0x11,"else narrowing was erased");
        sut.conditionalValue(true,7,256); require(sut.read()==7,"then result and unselected else");
        sut.conditionalValue(false,256,9); require(sut.read()==9,"else result and unselected then");
    }
    function test_nested_mapping_alias() public {
        MapDiscard sut=deployed(); sut.nested(3,1,17);
        panic(sut,abi.encodeCall(sut.nested,(3,0,99)),0x12,"nested discard was erased");
        require(sut.nestedRead(3)==17 && sut.nestedRead(4)==0,"nested rollback");
        sut.nested(3,1,99); require(sut.nestedRead(3)==99,"nested update control");
    }
    function test_named_tuple_is_not_an_erasure_permission() public {
        MapDiscard sut=deployed();
        panic(sut,abi.encodeCall(sut.namedTuple,(0,99)),0x12,"named tuple initializer was erased");
        sut.namedTuple(1,99); require(sut.read()==99,"named tuple control");
    }
    function test_borrowed_tuple_preserves_scalar_computation() public {
        MapDiscard sut=deployed();
        panic(sut,abi.encodeCall(sut.borrowedTuple,(0,99)),0x12,"borrowed tuple scalar was erased");
        sut.borrowedTuple(1,99); require(sut.read()==99,"borrowed tuple control");
    }
    function test_borrowed_tuple_preserves_place_selection() public {
        MapDiscard sut=deployed();
        panic(sut,abi.encodeCall(sut.borrowedIndexTuple,(0,99)),0x12,"borrowed tuple key was erased");
        sut.borrowedIndexTuple(1,99); require(sut.read()==99,"borrowed tuple key control");
    }
    function test_phased_failure_rolls_back_prior_phase() public {
        MapDiscard sut=deployed();
        panic(sut,abi.encodeCall(sut.staged,(0,99)),0x12,"phased discard was erased");
        require(sut.m_marker()==0,"prior phase rollback");
        sut.staged(1,99); require(sut.read()==99 && sut.m_marker()==1,"phased commit control");
    }
    function test_scalar_neighbor_preserves_discard() public {
        MapDiscard sut=deployed();
        panic(sut,abi.encodeCall(sut.scalar,(0,99)),0x12,"scalar discard was erased");
        require(sut.m_scalar()==0,"scalar rollback");
        sut.scalar(1,99); require(sut.m_scalar()==99,"scalar control");
    }
    function test_scalar_borrowed_tuple_preserves_discard() public {
        MapDiscard sut=deployed();
        panic(sut,abi.encodeCall(sut.scalarBorrowed,(0,99)),0x12,"scalar borrowed tuple was erased");
        require(sut.m_scalar()==0,"scalar borrowed rollback");
        sut.scalarBorrowed(1,99); require(sut.m_scalar()==99,"scalar borrowed control");
    }
    function test_vector_neighbor_preserves_discard() public {
        MapDiscard sut=deployed();
        panic(sut,abi.encodeCall(sut.vector,(0,99)),0x12,"vector discard was erased");
        require(sut.itemCount()==0,"vector rollback");
        sut.vector(1,99); require(sut.itemCount()==1,"vector control");
    }
    function test_expression_neighbor_preserves_discard() public {
        MapDiscard sut=deployed();
        panic(sut,abi.encodeCall(sut.ordinary,(0,99)),0x12,"ordinary discard was erased");
        require(sut.ordinary(1,99)==99,"ordinary control");
    }
}
