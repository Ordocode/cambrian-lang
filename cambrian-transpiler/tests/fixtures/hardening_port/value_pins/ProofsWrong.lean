-- Copyright (C) 2025-2026 The Cambrian Authors
-- SPDX-License-Identifier: GPL-3.0-only

import Cambrian.Generated.VaultSpec

-- The negation of every statement generated from WrongValuePins.cam, under
-- either numerics (members are `Nat` or `Cambrian.U256`).

macro "refute " h:term " as " n:num " = " m:num : tactic =>
  `(tactic| first
    | exact absurd (show ($n : Nat) = $m from $h) (by decide)
    | exact absurd (show ($n : Cambrian.U256) = $m from $h) (by decide))

open Vault.Spec Vault.Spec.Invariants

example : ¬ type_of% @Properties.the_pin_reaches_every_call := fun h => by refute h as 7 = 14
example : ¬ type_of% @Properties.the_deployment_takes_the_pin := fun h => by refute h as 0 = 7
example : ¬ type_of% @nothing_is_paid.nothing_is_paid := fun h => by refute (h [.pay]) as 3 = 0
example : ¬ type_of% @a_pin_stops_the_other_actions.a_pin_stops_the_other_actions :=
  fun h => by refute (h [.poke]) as 1 = 0
example : ¬ type_of% @no_value_is_paid.no_value_is_paid := fun h => by refute (h [.pay] 1 rfl) as 1 = 0
