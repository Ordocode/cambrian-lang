-- Copyright (C) 2025-2026 The Cambrian Authors
-- SPDX-License-Identifier: GPL-3.0-only

import Cambrian.Generated.VaultSpec

-- Every statement generated from ValueReads.cam, proved without `sorry`.

open Vault.Spec

example : type_of% @Tests.a_read_before_the_call := ⟨rfl, rfl, rfl, rfl⟩
example : type_of% @Tests.an_argument_reads_the_value_sent_with_it := ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
example : type_of% @Tests.the_last_step_wins := ⟨rfl, rfl, rfl⟩
example : type_of% @Tests.the_value_is_fixed_when_the_step_runs := ⟨rfl, rfl, rfl⟩
example : type_of% @Tests.a_rejected_value_is_read_by_its_expectations_only := ⟨rfl, rfl, rfl, rfl⟩
example : type_of% @Tests.a_deploy_sends_the_value := ⟨rfl, rfl, rfl, rfl⟩

example : type_of% @Properties.a_precondition_reads_the_value_of_its_step := by
  intro amount ctx inst w w sent v positive other ctx_call w'
  have total : (w'.vault inst).m_total = v := Nat.zero_add _
  exact ⟨total, total.symm ▸ positive, total.symm ▸ other⟩

example : type_of% @Properties.a_pin_is_read_up_to_the_first_call := by
  intros
  rfl
