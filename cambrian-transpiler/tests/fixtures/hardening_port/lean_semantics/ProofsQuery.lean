-- Copyright (C) 2025-2026 The Cambrian Authors
-- SPDX-License-Identifier: GPL-3.0-only

import Lean
import Cambrian.Generated.VaultSpec

open Lean Meta Elab Command

/-- `observe thm as name`: `name trace` is the body of `thm : ∀ trace, body`. -/
elab "observe " thm:ident " as " name:ident : command => do
  liftTermElabM do
    let info ← getConstInfo (← realizeGlobalConstNoOverload thm)
    let .forallE n ty body bi := info.type | throwError "not a ∀"
    addDecl (.defnDecl {
      name := name.getId, levelParams := [], type := .forallE n ty (mkSort .zero) bi,
      value := .lam n ty body bi, hints := .abbrev, safety := .safe })

namespace QueryObserver
open Vault.Spec.Invariants

observe world_view_agrees_with_token.world_view_agrees_with_token as agrees
observe short_circuit.short_circuit as short

-- The statement assumes its instances' addresses are distinct (plan
-- `lean-scenario-address-distinctness`). Addresses are opaque, so it is
-- refuted under those premises: they are the hypotheses below, and the
-- goal they lead to is decided false.
abbrev Premises : Prop :=
  Cambrian.AddressPremise (Vault.address {}) (0 : Cambrian.Address) ∧
  Cambrian.AddressPremise (Token.address {}) (0 : Cambrian.Address) ∧
  Cambrian.AddressPremise (Token.address {}) (Vault.address {})

-- The trace starts from `State.default` (W13): `balanceOf` throws, so the
-- check fails rather than comparing a default value.
theorem refuted_empty : Premises → ¬agrees [] := by
  rintro ⟨p₁, p₂, p₃⟩; unfold agrees; intro h; have g := h p₁ p₂ p₃; revert g; decide
example : agrees [.tok_set 19] := by unfold agrees; decide
theorem refuted_zero : Premises → ¬agrees [.tok_set 0] := by
  rintro ⟨p₁, p₂, p₃⟩; unfold agrees; intro h; have g := h p₁ p₂ p₃; revert g; decide
example : short [.tok_set 0] := by unfold short; decide
end QueryObserver
