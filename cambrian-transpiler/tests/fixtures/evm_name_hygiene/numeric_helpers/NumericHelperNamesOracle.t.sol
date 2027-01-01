// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

// Ported from cambrian-hardening `tests/solidity_numeric_helper_hygiene.rs` (the implicit-narrowing checks are gone with the `implicit` route (Y01, C17)).
pragma solidity ^0.8.24;
import {Probe,NumericNames,CambrianFactory} from "../src/_numeric_helpers_project.sol";
contract NumericHelperNamesOracle {
    function deploy() private returns(NumericNames sut) {
        CambrianFactory factory=new CambrianFactory();
        sut=NumericNames(factory.deployNumericNames());
    }
    function testOriginalAuthoredFunctionRetainsItsMeaning() public {
        CambrianFactory factory=new CambrianFactory();
        Probe original=Probe(factory.deployProbe());
        require(original.run(113)==7, "original authored function returns seven");
    }
    function testAuthoredCallableAndRealNarrowingRemainDistinct() public {
        NumericNames sut=deploy();
        require(sut.authored(113)==7, "authored numeric callable retained");
        require(sut.narrow(113)==113, "real narrowing does not call authored function");
        require(sut.add(113,17)==130, "explicitly narrowed operands retain arithmetic");
    }
    function testAuthoredSignBridgesAndCheckedConversionsRemainDistinct() public {
        NumericNames sut=deploy();
        require(sut.authoredI(19)==31, "authored signed to unsigned bridge retained");
        require(sut.authoredU(23)==37, "authored unsigned to signed bridge retained");
        require(sut.unsignedResult(19)==19 && sut.signedResult(23)==23, "real sign conversions retain operands");
    }
    function testExistingRangeFailuresRemainFailures() public {
        NumericNames sut=deploy();
        (bool explicitOk,bytes memory explicitData)=address(sut).call(abi.encodeWithSignature("narrow(uint256)",uint256(1)<<64));
        (bool unsignedOk,bytes memory unsignedData)=address(sut).call(abi.encodeWithSignature("unsignedResult(int64)",int64(-1)));
        (bool signedOk,bytes memory signedData)=address(sut).call(abi.encodeWithSignature("signedResult(uint256)",uint256(1)<<63));
        bytes32 panic=keccak256(abi.encodeWithSignature("Panic(uint256)",0x11));
        require(!explicitOk && keccak256(explicitData)==panic, "explicit narrowing retains overflow panic");
        require(!unsignedOk && keccak256(unsignedData)==panic, "negative to unsigned retains overflow panic");
        require(!signedOk && keccak256(signedData)==panic, "unsigned to signed retains overflow panic");
    }
    function testLexicalScopesAndMemberNamesRemainSourceOwned() public {
        NumericNames sut=deploy();
        require(sut.parameter(91)==91, "authored helper-like parameter retained");
        require(sut.later(113)==126, "actual local remains independent from numeric helpers");
        require(sut._toUint32()==0, "authored member retains zero default");
    }
    function testAuthoredSumAndUnsignedBoundaryBehavior() public {
        NumericNames sut=deploy();
        uint64[] memory values=new uint64[](3);values[0]=2;values[1]=3;values[2]=7;
        require(sut.authoredSum(values)==29, "authored sum function not replaced by generated helper");
        require(sut.narrow(type(uint64).max)==type(uint64).max, "upper representable boundary retained");
        require(sut.add(type(uint64).max,0)==type(uint64).max, "exact upper result retained");
        (bool ok,bytes memory data)=address(sut).call(abi.encodeWithSignature("add(uint256,uint64)",uint256(type(uint64).max),uint64(1)));
        require(!ok && keccak256(data)==keccak256(abi.encodeWithSignature("Panic(uint256)",0x11)), "existing arithmetic overflow cannot be bypassed");
    }
}
