-- Copyright (C) 2025-2026 The Cambrian Authors
-- SPDX-License-Identifier: GPL-3.0-only

import Lean
import Cambrian.Generated.SignalSpec
open Lean Meta Elab Command
open Cambrian.Generated

/-- `observe thm as name`: `name` is the statement of `thm`. -/
elab "observe " thm:ident " as " name:ident : command => do
  liftTermElabM do
    let info ← getConstInfo (← realizeGlobalConstNoOverload thm)
    addDecl (.defnDecl {
      name := name.getId, levelParams := [], type := (mkSort Level.zero),
      value := info.type, hints := .abbrev, safety := .safe })

observe Signal.Spec.Tests.fresh as fresh
example : fresh := List.Sublist.refl _

-- An event of an earlier call does not count for this one.
observe Signal.Spec.Tests.old as old
example : ¬ old := fun h => by
  have h' : List.Sublist [Event.Mark 7] [] := h
  exact absurd (List.sublist_nil.mp h') (by simp)

-- The first of two events of the call matches.
observe Signal.Spec.Tests.first as first
example : first := List.Sublist.cons₂ _ (List.nil_sublist _)

observe Signal.Spec.Tests.both_in_order as bothInOrder
example : bothInOrder := List.Sublist.refl _

observe Signal.Spec.Tests.both_reversed as bothReversed
example : ¬ bothReversed := fun h => by
  have h' : List.Sublist [Event.Mark 8, Event.Mark 7] [Event.Mark 7, Event.Mark 8] := h
  cases h' with
  | cons _ h'' => simp at h''

-- A reverted call emits nothing.
observe Signal.Spec.Tests.emit_before_revert as emitBeforeRevert
example : ¬ emitBeforeRevert := fun h => h.1

-- The arguments are evaluated before the call: m_value is 3 there, the call
-- emits Mark(7).
observe Signal.Spec.Tests.member_read_before_the_call as memberRead
example : ¬ memberRead := fun h => by
  have h' : List.Sublist [Event.Mark 3] [Event.Mark 7] := h
  cases h' with
  | cons _ h'' => simp at h''

observe Signal.Spec.Tests.view_read_before_the_call as viewRead
example : ¬ viewRead := fun h => by
  have h' : List.Sublist [Event.Mark 3] [Event.Mark 7] := h
  cases h' with
  | cons _ h'' => simp at h''

observe Signal.Spec.Tests.let_read_before_the_call as letRead
example : ¬ letRead := fun h => by
  have h' : List.Sublist [Event.Mark 3] [Event.Mark 7] := h
  cases h' with
  | cons _ h'' => simp at h''

-- The call writes 7 and emits Mark(3); the pre-call read 3 matches it.
observe Signal.Spec.Tests.pre_call_read_matches as preCallRead
example : preCallRead := List.Sublist.refl _
