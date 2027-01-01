-- Copyright (C) 2025-2026 The Cambrian Authors
-- SPDX-License-Identifier: GPL-3.0-only

import Cambrian.Generated.VaultSpec

-- Every statement generated from SystemPins.cam, proved without `sorry`.

theorem paid_step (total pays v : Nat) (h : total = v * pays) : total + v = v * (pays + 1) := by
  rw [h, Nat.mul_succ]

section
open Vault.Spec.Invariants.every_payable_action_of_a_system

example : type_of% @every_payable_action_of_a_system := by
  intro trace ctx vault meter
  have run : ∀ trace w,
      ((w.vault vault).m_total = 3 * (w.vault vault).m_pays ∧ (w.meter meter).m_fed = 3 * (w.meter meter).m_feeds) →
      (((runTrace w ctx vault meter trace).vault vault).m_total = 3 * ((runTrace w ctx vault meter trace).vault vault).m_pays ∧
       ((runTrace w ctx vault meter trace).meter meter).m_fed = 3 * ((runTrace w ctx vault meter trace).meter meter).m_feeds) := by
    intro trace
    induction trace with
    | nil => exact fun _ h => h
    | cons a rest ih =>
      intro w h
      apply ih
      cases a with
      | vault_pay => exact ⟨paid_step _ _ 3 h.1, h.2⟩
      | vault_poke => exact h
      | meter_feed => exact ⟨h.1, paid_step _ _ 3 h.2⟩
      | meter_tick => exact h
  intros
  exact run trace _ ⟨rfl, rfl⟩
end

section
open Vault.Spec.Invariants.one_value_per_trace

example : type_of% @one_value_per_trace := by
  intro trace value ctx inst
  have run : ∀ trace w (c : Cambrian.MsgCtx), c.value = value →
      (w.vault inst).m_total = value.toNat * (w.vault inst).m_pays →
      ((runTrace w inst c trace).fst.vault inst).m_total
        = value.toNat * ((runTrace w inst c trace).fst.vault inst).m_pays := by
    intro trace
    induction trace with
    | nil => exact fun _ _ _ h => h
    | cons a rest ih =>
      intro w c sent h
      cases a with
      | pay i =>
        refine ih _ _ sent ?_
        have total : ((step w inst c (.pay i)).fst.vault inst).m_total = (w.vault inst).m_total + c.value.toNat := rfl
        have pays : ((step w inst c (.pay i)).fst.vault inst).m_pays = (w.vault inst).m_pays + 1 := rfl
        rw [total, pays, sent]
        exact paid_step _ _ _ h
      | poke i => exact ih _ _ sent h
      | advanceTime d => exact ih _ _ sent h
  intros
  exact run trace _ _ rfl (Nat.mul_zero _).symm
end
