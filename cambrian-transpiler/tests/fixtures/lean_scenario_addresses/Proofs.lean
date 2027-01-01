-- Copyright (C) 2025-2026 The Cambrian Authors
-- SPDX-License-Identifier: GPL-3.0-only

-- Plan `lean-scenario-address-distinctness`: the generated statement of
-- "a literal account is not an instance" (`Scenario.cam`) carries its own
-- address premises, so it is proved exactly as generated: `Book.poke`
-- resolves the stored coin address to the live `Coin` and runs its real
-- `credit`, which needs the coin's address to differ from the book's.

import Cambrian.Generated.BookSpec
open Cambrian Cambrian.Generated

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

theorem a_literal_account_is_not_an_instance_holds :
    type_of% @Book.Spec.Tests.a_literal_account_is_not_an_instance := by
  intro host _
  dsimp only
  intro h1 h2 h3 h4 h5
  simp only [Cambrian.addressPremise_iff, BitVec.ofNat_eq_ofNat] at h1 h2 h3 h4 h5
  simp (config := { maxSteps := 10000000, decide := true })
    [Coin.Routes.constructor, Coin.Routes.credit, Coin.Routes.count, Coin.Members.M_m_n.constructor,
     Coin.Members.M_m_n.credit, Coin.State.default, Book.Routes.constructor, Book.Routes.poke,
     Book.Members.M_m_coin.constructor, Book.State.default, World.withCoin, World.withBook,
     World.resolveCoin, World.claimed, World.default, Storage.default, WorldState.logCall,
     pure, Except.pure, bind, Except.bind, Id.run, Except.map,
     h1, h2, h3, h4, h5, h1.symm, h2.symm, h3.symm, h4.symm, h5.symm]
#print axioms a_literal_account_is_not_an_instance_holds
