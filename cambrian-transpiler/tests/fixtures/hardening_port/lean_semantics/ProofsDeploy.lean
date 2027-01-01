-- Copyright (C) 2025-2026 The Cambrian Authors
-- SPDX-License-Identifier: GPL-3.0-only

import Lean
import Cambrian.Generated.SpenderSpec

open Lean Meta Elab Command

/-- `observe thm as name`: `name x` is the body of `thm : ∀ x, body`. -/
elab "observe " thm:ident " as " name:ident : command => do
  liftTermElabM do
    let info ← getConstInfo (← realizeGlobalConstNoOverload thm)
    let .forallE n ty body bi := info.type | throwError "not a ∀"
    addDecl (.defnDecl {
      name := name.getId, levelParams := [], type := .forallE n ty (mkSort .zero) bi,
      value := .lam n ty body bi, hints := .abbrev, safety := .safe })

namespace DeployObserver
observe Spender.Spec.Properties.cross_entity_deploy as crossDeploy

example : crossDeploy 1 := by unfold crossDeploy; decide
example : crossDeploy 1000 := by unfold crossDeploy; decide
end DeployObserver
