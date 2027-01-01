-- Copyright (C) 2025-2026 The Cambrian Authors
-- SPDX-License-Identifier: GPL-3.0-only

-- Each expected value is `cast calldata`-shaped bytes (`cast abi-encode` after the
-- selector) for the same arguments, read as one big-endian number of that many bytes.

import Cambrian.Generated.Calls
open Cambrian

def s0 : Calls.State := { m_owner := 0xcc, m_data := [] }

example : Calls.Members.M_m_data.bare s0 MsgCtx.default BlockEnv.default {} 0xa9059cbb
    = abiPackedNat 4 0xa9059cbb := by
  unfold Calls.Members.M_m_data.bare
  decide +kernel

example : Calls.Members.M_m_data.scalars s0 MsgCtx.default BlockEnv.default {} 5 (-3) 0xaa true
    = abiPackedNat 132 0x010203040000000000000000000000000000000000000000000000000000000000000005fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd00000000000000000000000000000000000000000000000000000000000000aa0000000000000000000000000000000000000000000000000000000000000001 := by
  unfold Calls.Members.M_m_data.scalars
  decide +kernel

example : Calls.Members.M_m_data.transfer s0 MsgCtx.default BlockEnv.default {} { recipient := 0xbb, amount := 7 }
    = abiPackedNat 68 0xa9059cbb00000000000000000000000000000000000000000000000000000000000000bb0000000000000000000000000000000000000000000000000000000000000007 := by
  unfold Calls.Members.M_m_data.transfer Cambrian.Generated.Pure.transferData
  decide +kernel

example : Calls.Members.M_m_data.named s0 MsgCtx.default BlockEnv.default {} { id := 3, label := "lbl" } [1, 2]
    = abiPackedNat 324 0xdeadbeef000000000000000000000000000000000000000000000000000000000000006000000000000000000000000000000000000000000000000000000000000000e000000000000000000000000000000000000000000000000000000000000000cc0000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000036c626c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000002 := by
  unfold Calls.Members.M_m_data.named
  decide +kernel

example : Calls.Members.M_m_data.literal s0 MsgCtx.default BlockEnv.default {}
    = abiPackedNat 36 0x1122334400000000000000000000000000000000000000000000000000000000000000cc := by
  unfold Calls.Members.M_m_data.literal
  decide +kernel
