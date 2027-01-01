-- Copyright (C) 2025-2026 The Cambrian Authors
-- SPDX-License-Identifier: GPL-3.0-only

import Lean
import Cambrian.Generated.GuardSpec
import Cambrian.Generated.InlineSpec
import Cambrian.Generated.SplitSpec
open Lean Meta Elab Command
open Cambrian.Generated

/-- `observe thm as name`: `name` is the statement of `thm`. -/
elab "observe " thm:ident " as " name:ident : command => do
  liftTermElabM do
    let info ← getConstInfo (← realizeGlobalConstNoOverload thm)
    addDecl (.defnDecl {
      name := name.getId, levelParams := [], type := (mkSort Level.zero),
      value := info.type, hints := .abbrev, safety := .safe })

observe Guard.Spec.Tests.deployed_token_has_code as deployed
observe Inline.Spec.Tests.inline_constructor_sees_no_own_code as inlineNone
observe Split.Spec.Tests.initializer_sees_own_code as splitSome
observe Guard.Spec.Tests.foreign_address_has_no_code as foreign

-- The deployed peer has code: its own entity's opaque, positive size.
example : deployed := by
  unfold deployed
  dsimp only
  intro _ _ _
  have hpos := (World.runtimeCodeToken).property
  simp [Guard.Routes.check, Guard.Routes.constructor, Token.Routes.constructor,
    World.codeSize, World.withGuard, World.withToken, World.default, Storage.default]
  simp [BitVec.lt_def] at hpos
  have h0 : BitVec.toNat World.runtimeCodeToken.val ≠ 0 := by omega
  simp only [h0, if_false]
  exact True.intro

-- An inline constructor sees no code at its own address.
example : inlineNone := by
  unfold inlineNone
  simp [Inline.Routes.constructor, World.withInline, World.default, Storage.default]
  exact True.intro

-- The factory initializer runs after the runtime code is installed.
example : splitSome := by
  unfold splitSome
  have hpos := (World.runtimeCodeSplit).property
  simp [Split.Routes.constructor, World.codeSize, World.withSplit, World.default, Storage.default]
  simp [BitVec.lt_def] at hpos
  have h0 : BitVec.toNat World.runtimeCodeSplit.val ≠ 0 := by omega
  simp only [h0, if_false]
  exact True.intro

-- The fresh world: no live instance, no foreign code.
example : World.codeSize World.default 241 = 0 := by
  simp [World.codeSize, World.default, Storage.default]

-- The foreign address: provable once no live instance sits at it. The
-- statement carries that premise itself (plan
-- `lean-scenario-address-distinctness`; addresses are opaque, land audit G).
example : foreign := by
  unfold foreign
  dsimp only
  intro _ h
  simp [Guard.Routes.check, Guard.Routes.constructor, World.codeSize, World.withGuard,
    World.default, Storage.default]
  have h' : Guard.address {} ≠ 241#160 := h
  simp only [h', if_false]
  rfl

