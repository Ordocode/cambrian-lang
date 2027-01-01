-- Copyright (C) 2025-2026 The Cambrian Authors
-- SPDX-License-Identifier: GPL-3.0-only

import Lean
import Cambrian.Generated.OwnedSpec
import Cambrian.Generated.BuilderSpec
open Lean Meta Elab Command

/-- `observe thm as name`: `name` is the statement of `thm`. -/
elab "observe " thm:ident " as " name:ident : command => do
  liftTermElabM do
    let info ← getConstInfo (← realizeGlobalConstNoOverload thm)
    let ty := info.type
    addDecl (.defnDecl {
      name := name.getId, levelParams := [], type := (mkSort Level.zero),
      value := ty, hints := .abbrev, safety := .safe })

observe Owned.Spec.Tests.body_owned_prefix_is_not_occupied as emitted0
instance : Decidable emitted0 := by
  unfold emitted0
  try dsimp only
  repeat
    first
    | exact inferInstance
    | split
  all_goals infer_instance
example : emitted0 := by decide

observe Owned.Spec.Tests.first_construction_at_default_identity as emitted1
instance : Decidable emitted1 := by
  unfold emitted1
  try dsimp only
  repeat
    first
    | exact inferInstance
    | split
  all_goals infer_instance
example : emitted1 := by decide

observe Builder.Spec.Tests.authored_construction_really_occupies_identity as emitted2
instance : Decidable emitted2 := by
  unfold emitted2
  try dsimp only
  repeat
    first
    | exact inferInstance
    | split
  all_goals infer_instance
example : emitted2 := by decide

observe Owned.Spec.Properties.body_owned_property_prefix_is_not_occupied as emitted3
instance : Decidable emitted3 := by
  unfold emitted3
  try dsimp only
  repeat
    first
    | exact inferInstance
    | split
  all_goals infer_instance
example : emitted3 := by decide

