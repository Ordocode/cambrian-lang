// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

// Ported from cambrian-hardening `tests/solidity_foreign_constant_hygiene.rs` (oracle unchanged).
pragma solidity ^0.8.24;
import {Reader,CollisionProbe,CambrianFactory,__cam_const_Token} from "../src/_constant_libraries_project.sol";
contract ForeignConstantNamesOracle {
    function deploy() private returns (CollisionProbe) {
        CambrianFactory factory = new CambrianFactory();
        return CollisionProbe(factory.deployCollisionProbe());
    }
    function testOriginalSourceReadsItsActualConstant() public {
        CambrianFactory factory = new CambrianFactory();
        Reader reader = Reader(factory.deployReader());
        require(reader.read() == 7, "original owner and value");
    }
    function testSeparateOwnersRetainSeparateValues() public {
        CollisionProbe probe = deploy();
        require(probe.tokenValue() == 7, "Token owner is not Other");
        require(probe.otherValue() == 13, "Other owner remains thirteen");
    }
    function testMemberUsesTheSameSelectedOwner() public {
        CollisionProbe probe = deploy();
        require(probe.stored() == 7, "constructor member value");
        probe.store();
        require(probe.stored() == 7, "transform member value");
    }
    function testAuthoredLibraryRemainsAuthored() public pure {
        require(__cam_const_Token.MARKER == 29, "authored library marker");
    }
}
