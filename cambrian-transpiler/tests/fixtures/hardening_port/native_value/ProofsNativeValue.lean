-- Copyright (C) 2025-2026 The Cambrian Authors
-- SPDX-License-Identifier: GPL-3.0-only

import Cambrian.Generated.SeatsSpec
import Cambrian.Generated.SenderSpec

-- Every statement generated from NativeValue.cam, proved without `sorry`.

open Seats.Spec in
section
example : type_of% @Tests.value_is_rejected := ⟨rfl, rfl⟩
example : type_of% @Tests.rejection_precedes_the_route_s_guard := rfl
example : type_of% @Tests.the_guard_answers_without_value := rfl
example : type_of% @Tests.a_route_that_cannot_fail_rejects_value := rfl
example : type_of% @Tests.a_returning_route_rejects_value := rfl
example : type_of% @Tests.zero_is_an_ordinary_call := rfl
example : type_of% @Tests.computed_zero_is_an_ordinary_call := ⟨rfl, rfl, rfl⟩
example : type_of% @Tests.value_reaches_one_call := ⟨rfl, rfl⟩
example : type_of% @Tests.a_deploy_takes_the_value := rfl
example : type_of% @Tests.an_internal_call_keeps_the_message := rfl
example : type_of% @Properties.a_pinned_value_is_rejected := rfl
end

open Sender.Spec in
section
example : type_of% @Tests.a_peer_rejects_value := fun _ _ _ => rfl
example : type_of% @Tests.zero_to_a_non_payable_fallback := fun _ _ _ => rfl
example : type_of% @Tests.literal_zero_to_a_non_payable_fallback := fun _ _ _ => rfl
example : type_of% @Tests.zero_to_a_private_route := rfl
example : type_of% @Tests.value_to_a_private_route := rfl
end

example : Sender.Routes.poke .default {} .default 5 = .error (.ofNat 90005) := rfl

-- The receiver resolved at run time: the live `Sink` at its address.
theorem resolves_the_live_sink (w : Cambrian.Generated.World) (ne : Sink.address {} ≠ Sender.address {})
    (seats : w.storage.seats_live = []) (sender : w.storage.sender_live = [{}]) (sink : w.storage.sink_live = [{}]) :
    w.resolveSink (Sink.address {}) = some {} := by
  simp [Cambrian.Generated.World.resolveSink, seats, sender, sink, Ne.symm ne]

example : type_of% @Sender.Spec.Tests.zero_to_a_non_payable_fallback_at_run_time := by
  intro host _ ctx inst w w sink _ _ ne w1 w2
  have run := resolves_the_live_sink
    (Cambrian.WorldState.logCall
      (Cambrian.Generated.World.withSender w2 inst { (w2.storage.sender inst) with m_sent := 1 })
      { depth := ctx.depth, source := Sender.address inst, target := Sink.address sink, value := 0#256, kind := .raw })
    ne rfl rfl rfl
  unfold Sender.Routes.pokeAt
  -- Under `overflow-panic` the member transform can fail: it answers 1 first.
  first
    | (simp only [bind, Except.bind, pure, Except.pure]
       erw [run]
       rfl)
    | (have sent : ∀ c, Sender.Members.M_m_sent.pokeAt (w2.storage.sender inst) c w2.block inst (Sink.address sink) 0
          = .ok 1 := fun _ => rfl
       simp only [bind, Except.bind, pure, Except.pure]
       erw [sent]
       dsimp only
       erw [run]
       rfl)
