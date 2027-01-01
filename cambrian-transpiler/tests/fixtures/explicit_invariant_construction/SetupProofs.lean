-- Copyright (C) 2025-2026 The Cambrian Authors
-- SPDX-License-Identifier: GPL-3.0-only

-- Independent compiler-regression proofs, not generated specification theorems.
-- Import only generated executable routes: no unfinished Spec theorem is used.
import Cambrian.Generated.RosterRoutes

theorem duplicate_keys_reject
    (w : Cambrian.Generated.World) (inst : Roster.Identity) (ctx : Cambrian.MsgCtx) :
    Roster.Routes.constructor w inst ctx 17 17 7 =
      .error (Cambrian.ThrowCode.ofNat 101) := by
  rfl

theorem rejected_setup_is_false
    (w : Cambrian.Generated.World) (inst : Roster.Identity) (ctx : Cambrian.MsgCtx)
    (P : Cambrian.Generated.World → Prop) :
    ¬ Cambrian.RouteResult.okAnd (Roster.Routes.constructor w inst ctx 17 17 7) P := by
  change ¬ False
  simp

theorem accepted_setup_initializes_state
    (w : Cambrian.Generated.World) (inst : Roster.Identity) (ctx : Cambrian.MsgCtx) :
    match Roster.Routes.constructor w inst ctx 17 34 7 with
    | .error _ => False
    | .ok w' => (w'.storage.roster inst).m_count = 0 ∧ (w'.storage.roster inst).m_limit = 7 := by
  simp [Roster.Routes.constructor, Cambrian.Generated.World.withRoster,
    Roster.Members.M_m_count.constructor, Roster.Members.M_m_limit.constructor,
    Pure.pure, Except.pure, Bind.bind, Except.bind]

#print axioms duplicate_keys_reject
#print axioms rejected_setup_is_false
#print axioms accepted_setup_initializes_state
