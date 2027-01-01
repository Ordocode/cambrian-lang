-- Copyright (C) 2025-2026 The Cambrian Authors
-- SPDX-License-Identifier: GPL-3.0-only

import Cambrian.Generated.VaultSpec

-- The negation of every statement generated from WrongValueReads.cam, under
-- either numerics (members are `Nat` or `Cambrian.U256`).

macro "refute " h:term " as " n:num " = " m:num : tactic =>
  `(tactic| first
    | exact absurd (show ($n : Nat) = $m from $h) (by decide)
    | exact absurd (show ($n : Cambrian.U256) = $m from $h) (by decide))

open Vault.Spec

example : ¬ type_of% @Tests.a_pending_value_reads_as_zero := fun h => by refute h as 5 = 0
example : ¬ type_of% @Tests.an_argument_misses_the_value := fun h => by refute h as 5 = 0
example : ¬ type_of% @Tests.the_value_stays_after_its_call := fun h => by refute h as 0 = 5
example : ¬ type_of% @Tests.the_value_follows_the_state := fun h => by refute h as 3 = 6
example : ¬ type_of% @Properties.a_precondition_on_the_value_is_vacuous :=
  fun h => by refute (h 6 (by decide)) as 6 = 0
