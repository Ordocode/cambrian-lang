// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

// Ported from cambrian-hardening `tests/solidity_source_binder_hygiene.rs` (oracle unchanged).
pragma solidity ^0.8.24;
import {Probe, BinderCases, CambrianFactory} from "../src/_binders_project.sol";
contract SourceBinderOracle {
    function deploy() private returns (Probe original, BinderCases companion) {
        CambrianFactory factory = new CambrianFactory();
        original = Probe(factory.deployProbe());
        companion = BinderCases(factory.deployBinderCases());
    }
    function testOriginalAndReversedUnequalSentinels() public {
        (Probe original, BinderCases companion) = deploy();
        require(original.sum(11, 29) == 40, "unchanged original sum retained");
        require(original.sum(29, 11) == 40, "unchanged original reverse inputs retained");
        require(companion.ordered(11, 29) == 1129, "ordered binder sentinel retained");
        require(companion.reverse(29, 11) == 1129, "reversed declaration binds original ordinals");
        require(companion.reverse(11, 29) == 2911, "noncommutative reverse distinguishes order");
    }
    function testLeadingUnderscoreChain() public {
        (, BinderCases companion) = deploy();
        require(companion.underscores(1, 2, 3, 4) == 1234, "underscore chain keeps four distinct values");
        require(companion.underscores(4, 3, 2, 1) == 4321, "underscore chain keeps reversed values");
    }
    function testLocalPureAndClosureJoins() public {
        (, BinderCases companion) = deploy();
        require(companion.localJoin(11, 29) == 1129, "source locals retain pure call operands");
        require(companion.localJoin(29, 11) == 2911, "local ordering retained");
        require(companion.pureJoin(11, 29) == 1129, "pure formals retain route operands");
        uint64[] memory values = new uint64[](2);
        values[0] = 11;
        values[1] = 29;
        require(companion.iterJoin(values) == 1129, "closure binders retain fold accumulator and element");
        values[0] = 29;
        values[1] = 11;
        require(companion.iterJoin(values) == 2911, "closure order retained");
    }
    function testPhaseHoistedSourceLocals() public {
        (, BinderCases companion) = deploy();
        require(companion.phaseJoin(11, 29) == 1129, "phase locals preserve ordered values");
        require(companion.phaseJoin(29, 11) == 2911, "phase locals preserve reverse values");
    }
}
