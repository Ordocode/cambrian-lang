-- Copyright (C) 2025-2026 The Cambrian Authors
-- SPDX-License-Identifier: GPL-3.0-only

import Cambrian.Generated.MapPinProbeSpec

-- This is the emitted statement, with the accidentally implicit prefix input
-- made explicit for diagnosis. The source has only the local SEED = 1.
def emittedGoal (initialSeed : Cambrian.Address) : Prop :=
  let ctx := Cambrian.MsgCtx.default
  let inst : MapPinProbe.Identity := {}
  let w := Cambrian.Generated.World.withMapPinProbe Cambrian.Generated.World.default inst
    ({ MapPinProbe.State.default with
      m_balances := Cambrian.AddressMap.insert Cambrian.AddressMap.empty initialSeed (10 : BitVec 64) })
  let SEED := (1 : Cambrian.Address)
  let w := MapPinProbe.Routes.credit w inst ctx SEED 5
  let result := MapPinProbe.Routes.read w inst ctx SEED
  result.snd = 15

example : emittedGoal 1 := by unfold emittedGoal; decide
example : ¬ emittedGoal 2 := by unfold emittedGoal; decide

-- This type checks only because the mis-scoped generated theorem has gained
-- an implicit SEED argument and contains sorry; it is not proof evidence.
example : emittedGoal 2 := by
  exact MapPinProbe.Spec.Tests.mapping_pin_credit (SEED := (2 : Cambrian.Address))

#print MapPinProbe.Spec.Tests.mapping_pin_credit
#print axioms MapPinProbe.Spec.Tests.mapping_pin_credit
