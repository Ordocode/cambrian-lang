-- Copyright (C) 2025-2026 The Cambrian Authors
-- SPDX-License-Identifier: GPL-3.0-only

import Lean
import Cambrian.Generated.CounterSpec
import Cambrian.Generated.GaugeSpec
open Lean Meta Elab Command

/-- `observe thm as name`: `name` is the statement of `thm`. -/
elab "observe " thm:ident " as " name:ident : command => do
  liftTermElabM do
    let info ← getConstInfo (← realizeGlobalConstNoOverload thm)
    addDecl (.defnDecl {
      name := name.getId, levelParams := [], type := (mkSort Level.zero),
      value := info.type, hints := .abbrev, safety := .safe })

-- A: the checks before a final expected throw are part of the goal.
observe Counter.Spec.Tests.wrong_return_then_throw as wrongReturn
example : ¬ wrongReturn := fun h => (by decide : ¬ ((7 : Nat) = 8)) h.1
observe Counter.Spec.Tests.wrong_state_then_throw as wrongState
example : ¬ wrongState := fun h => (by decide : ¬ ((7 : Nat) = 8)) h.1
observe Counter.Spec.Tests.right_return_then_throw as rightReturn
example : rightReturn := ⟨rfl, rfl⟩

-- C: `expect state` reads the subject the last successful deploy made.
observe Gauge.Spec.Tests.deployed_subject as deployed
example : deployed := rfl
observe Gauge.Spec.Tests.deployed_subject_zero as deployedZero
example : ¬ deployedZero := fun h => (by decide : ¬ ((7 : Nat) = 0)) h
observe Gauge.Spec.Tests.latest_deployed_subject as latest
-- Two instances: the statement first binds its address premises.
example : latest := by unfold latest; intros; exact ⟨rfl, rfl⟩
