-- Copyright (C) 2025-2026 The Cambrian Authors
-- SPDX-License-Identifier: GPL-3.0-only

-- `address_cast.cam` on Lean (C37 / C49): the cast keeps the address, as
-- `P11bAddressCast.t.sol` checks on EVM. `held` crosses the opaque extern call
-- and is checked on Forge only.
import Cambrian.Generated.VaultRoutes

open Cambrian Cambrian.Generated

abbrev ctx : MsgCtx := MsgCtx.default
def tok : Address := 0x1234
abbrev v : Vault.Identity := { m_token := tok }

def w0 : World := Vault.Routes.constructor World.default v ctx

example : (Vault.Routes.asset w0 v ctx).2 = tok := by decide

#eval IO.println "address cast decided"
