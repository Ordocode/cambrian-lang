-- Copyright (C) 2025-2026 The Cambrian Authors
-- SPDX-License-Identifier: GPL-3.0-only

import Cambrian.Generated.ParentSpec
open Cambrian Cambrian.Generated

/-- Unfolds routes, setters and the call log; the generated ladder only knows
the subject's setter. -/
macro "effects_simp" : tactic => `(tactic|
  simp (config := { contextual := true }) [cambrian_route_simp, cambrian_member_simp,
    cambrian_pre_simp, cambrian_except_simp, World.parent, World.withParent, World.withPeer,
    World.withChild, World.withMid, World.default, Storage.default, MsgCtx.default,
    BlockEnv.default, Parent.State.default, Peer.State.default, Mid.State.default,
    Child.State.default, WorldState.transfer])

example : type_of% @Parent.Spec.Tests.no_call_has_no_effects := by effects_simp
example : type_of% @Parent.Spec.Tests.a_deploy_is_one_entry := by effects_simp
example : type_of% @Parent.Spec.Tests.a_typed_send_carries_its_message := by effects_simp
-- The raw transfer is a self-transfer if the child's address is the parent's.
example : type_of% @Parent.Spec.Tests.order_and_count_are_exact := by
  effects_simp
  by_cases h : Parent.address {} = Child.address { m_id := 9 } <;> simp only [h, ite_true, ite_false] <;> effects_simp
example : type_of% @Parent.Spec.Tests.a_gap_matches_any_run := by
  effects_simp
  by_cases h : Parent.address {} = Child.address { m_id := 9 } <;> simp only [h, ite_true, ite_false] <;> effects_simp
example : type_of% @Parent.Spec.Tests.a_callee_s_calls_are_not_direct_calls := by effects_simp
example : type_of% @Parent.Spec.Tests.a_reverted_call_has_no_effects := by effects_simp

/-- The list is exact: a send is not "no effects". -/
example :
    let w := World.withPeer (World.withParent World.default {} Parent.State.default) {} Peer.State.default
    ¬ Effect.Matches ([] : List (Effect Call))
      (WorldState.directCalls (Parent.Routes.poke w {} MsgCtx.default 5) w.calls.length 0) := by
  effects_simp

/-- The callee's own call (`hit`, one level down) is not a direct call. -/
example :
    let w := World.withMid (World.withPeer (World.withParent World.default {} Parent.State.default) {}
      Peer.State.default) {} Mid.State.default
    ¬ Effect.Matches [Effect.msg (Mid.address {}) (Call.Mid_relay 4), Effect.msg (Peer.address {}) (Call.Peer_hit 4)]
      (WorldState.directCalls (Parent.Routes.chain w {} MsgCtx.default 4) w.calls.length 0) := by
  effects_simp

/-- A message sent without a value carries `msg.value = 0`, whatever value the
sender's own call carried (as on EVM). -/
example :
    let w := World.withPeer (World.withParent World.default {} Parent.State.default) {} Peer.State.default
    let ctx := { MsgCtx.default with value := 5#256 }
    (World.peer (Parent.Routes.forward w {} ctx) {}).m_value = 0 := by
  effects_simp
  rfl
