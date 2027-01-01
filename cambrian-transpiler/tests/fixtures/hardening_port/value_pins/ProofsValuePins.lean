-- Copyright (C) 2025-2026 The Cambrian Authors
-- SPDX-License-Identifier: GPL-3.0-only

import Cambrian.Generated.VaultSpec

-- Every statement generated from ValuePins.cam, proved without `sorry`.

open Vault.Spec.Properties in
section
example : type_of% @the_pin_reaches_the_first_call_only := ⟨rfl, rfl, rfl, rfl⟩
example : type_of% @a_rejected_pin_is_spent := ⟨rfl, rfl⟩
example : type_of% @a_value_step_replaces_the_pin := rfl
example : type_of% @a_deploy_takes_the_pin := rfl
example : type_of% @any_pinned_value_reaches_the_first_call_only := by
  intro value ctx inst w w positive v w ctx' after w'
  have total : (w'.vault inst).m_total = 0 + value.toNat := rfl
  refine ⟨?_, ?_, rfl, rfl⟩
  · exact total.trans (Nat.zero_add _)
  · rw [total, Nat.zero_add]; exact positive
end

-- The invariant keeps this along every trace.
def Paid (v : Nat) (inst : Vault.Identity) (w : Cambrian.Generated.World) : Prop :=
  (w.vault inst).m_total = v * (w.vault inst).m_pays ∧ (w.vault inst).m_seed = 0

theorem paid_after_pay {v w inst} {ctx : Cambrian.MsgCtx} (sent : ctx.value.toNat = v) (h : Paid v inst w) :
    Paid v inst (Vault.Routes.pay w inst ctx) := by
  have total : ((Vault.Routes.pay w inst ctx).vault inst).m_total = (w.vault inst).m_total + ctx.value.toNat := rfl
  have pays : ((Vault.Routes.pay w inst ctx).vault inst).m_pays = (w.vault inst).m_pays + 1 := rfl
  exact ⟨by rw [total, pays, h.1, sent, Nat.mul_succ], h.2⟩

theorem paid_after_poke {v w inst ctx} (h : Paid v inst w) : Paid v inst (Vault.Routes.poke w inst ctx) := h

example : type_of% @Vault.Spec.Invariants.payable_actions_send_the_pin.payable_actions_send_the_pin := by
  intro trace ctx inst
  have run : ∀ trace w, Paid 3 inst w →
      Paid 3 inst (Vault.Spec.Invariants.payable_actions_send_the_pin.runTrace w inst ctx trace) := by
    intro trace
    induction trace with
    | nil => exact fun _ h => h
    | cons a rest ih =>
      intro w h
      apply ih
      cases a with
      | pay => exact paid_after_pay rfl h
      | poke => exact paid_after_poke h
  intros
  exact run trace _ ⟨rfl, rfl⟩
