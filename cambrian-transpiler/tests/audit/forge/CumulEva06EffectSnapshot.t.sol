// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

pragma solidity ^0.8.24;

import "forge-std/Test.sol";
import "../src/_cumul_eva06_ctor_effect_snapshot_project.sol";

/// PoC EVA-06 (effect arguments): ctor `deploy Child(m_n)` reads pre-commit m_n.
contract CumulEva06EffectSnapshotPoCTest is Test {
    function test_DESIRED_EVA06_ctorEffectReadsPreCommitSnapshot() public {
        CambrianFactory factory = new CambrianFactory();
        factory.deployP(9);
        assertGt(factory.predictChild(5).code.length, 0, "EVA-06: Child(pre-commit m_n = 5), as in Lean");
        assertEq(factory.predictChild(9).code.length, 0, "EVA-06: not Child(post-commit m_n = 9)");
    }
}
