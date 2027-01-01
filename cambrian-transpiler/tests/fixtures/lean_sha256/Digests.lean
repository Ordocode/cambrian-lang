-- Copyright (C) 2025-2026 The Cambrian Authors
-- SPDX-License-Identifier: GPL-3.0-only

-- Each expected digest is Python `hashlib.sha256` of the `abi.encodePacked`
-- bytes of the same arguments (`lean.sha256: concrete`).

import Cambrian.Generated.Digests
open Cambrian

def s0 : Digests.State := { m_owner := 0xcc, m_h := 0 }

example : Digests.Members.M_m_h.one s0 MsgCtx.default BlockEnv.default {} 5
    = 0x96de8fc8c256fa1e1556d41af431cace7dca68707c78dd88c3acab8b17164c47 := by
  unfold Digests.Members.M_m_h.one SHA256.digest
  decide +kernel

example : Digests.Members.M_m_h.packed s0 MsgCtx.default BlockEnv.default {} 5 (-3) 0xaa true
    = 0x842fdd81de06f5d6bec1cd83ec90e0d28ee3c04c0571a05115c21fa36daf87da := by
  unfold Digests.Members.M_m_h.packed SHA256.digest
  decide +kernel

example : Digests.Members.M_m_h.text s0 MsgCtx.default BlockEnv.default {} "hi"
    = 0x8f434346648f6b96df89dda901c5176b10a6d83961dd3c1ac88b59b2dc327aa4 := by
  unfold Digests.Members.M_m_h.text SHA256.digest
  decide +kernel

example : Digests.Members.M_m_h.pair s0 MsgCtx.default BlockEnv.default {} 1 2
    = 0xd6ba9329f8932c12192b37849f772104d20048f76434a3290512d9d814e4116f := by
  unfold Digests.Members.M_m_h.pair Cambrian.Generated.Pure.commit SHA256.digest
  decide +kernel

example : Digests.Members.M_m_h.empty s0 MsgCtx.default BlockEnv.default {}
    = 0xe3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 := by
  unfold Digests.Members.M_m_h.empty SHA256.digest
  decide +kernel
