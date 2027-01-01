-- Copyright (C) 2025-2026 The Cambrian Authors
-- SPDX-License-Identifier: GPL-3.0-only

-- Plan `typed-call-failure-remap`, Lean side: `Pool.pay`'s token call is
-- `transfer(to, 1) ~> t on revert throw 112`, to an extern token, so the call
-- is the host's. Whatever the host does, the route's outcome is the one
-- AC-15 requires.

import Cambrian.Generated.PoolRoutes
import Cambrian.Generated.PoolSpec
open Cambrian Cambrian.Generated

set_option maxHeartbeats 0

/-- The token refuses (any code, including the caller's own 101): `pay`
    aborts with exactly 112. -/
theorem refusal_is_112 (host : Host) (w : World) (inst : Pool.Identity) (ctx : MsgCtx)
    (t to : Address) (h_to : to ≠ 0#160) (e : ThrowCode)
    (h : ∀ w' ctx', host.Token_transfer w' ctx' t to 1 = .error e) :
    Pool.Routes.pay host w inst ctx t to = .error (ThrowCode.ofNat 112) := by
  simp [Pool.Routes.pay, h, h_to, bind, Except.bind, pure, Except.pure, Except.mapError]

/-- The token replies `false`: the route's own check, also 112. -/
theorem false_is_112 (host : Host) (w : World) (inst : Pool.Identity) (ctx : MsgCtx)
    (t to : Address) (h_to : to ≠ 0#160)
    (h : ∀ w' ctx', host.Token_transfer w' ctx' t to 1 = .ok (w', false)) :
    Pool.Routes.pay host w inst ctx t to = .error (ThrowCode.ofNat 112) := by
  simp [Pool.Routes.pay, h, h_to, bind, Except.bind, pure, Except.pure, Except.mapError]

/-- The token replies `true`: `pay` succeeds, and the count it committed
    before the call is kept. -/
theorem true_pays (host : Host) (w : World) (inst : Pool.Identity) (ctx : MsgCtx)
    (t to : Address) (h_to : to ≠ 0#160)
    (h : ∀ w' ctx', host.Token_transfer w' ctx' t to 1 = .ok (w', true)) :
    ∃ w', Pool.Routes.pay host w inst ctx t to = .ok w' ∧
      (w'.storage.pool inst).m_count = (w.storage.pool inst).m_count + 1 := by
  simp [Pool.Routes.pay, h, h_to, bind, Except.bind, pure, Except.pure, Except.mapError,
    World.withPool, Pool.Members.M_m_count.pay_sendIt, WorldState.logCall]

/-- The caller's own guard is not remapped. -/
theorem own_guard_keeps_101 (host : Host) (w : World) (inst : Pool.Identity) (ctx : MsgCtx) (t : Address) :
    Pool.Routes.pay host w inst ctx t 0 = .error (ThrowCode.ofNat 101) := by
  simp [Pool.Routes.pay, bind, Except.bind]

#print axioms refusal_is_112
#print axioms false_is_112
#print axioms true_pays
#print axioms own_guard_keeps_101

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

/-- A program token: the call resolves to the live `Refuser`, whose real
    `transfer` reverts with 7; the route aborts with 112 and its count is
    not kept. The generated statement, proved as generated. -/
theorem program_token_revert_is_112 :
    type_of% @Pool.Spec.Tests.a_program_token_s_revert_is_112 := by
  intro host _
  dsimp only
  intro h1 h2 h3 h4 h5
  simp only [Cambrian.addressPremise_iff, BitVec.ofNat_eq_ofNat] at h1 h2 h3 h4 h5
  simp (config := { maxSteps := 10000000, decide := true })
    [Pool.Routes.payRefuser, Pool.Routes.constructor, Pool.Routes.count, Refuser.Routes.constructor,
     Refuser.Routes.transfer, Pool.State.default, Refuser.State.default, World.withPool, World.withRefuser,
     World.resolveRefuser, World.claimed, World.default, Storage.default, WorldState.logCall,
     pure, Except.pure, bind, Except.bind, Except.mapError, Id.run,
     h1, h2, h3, h4, h5, h1.symm, h2.symm, h3.symm, h4.symm, h5.symm]
#print axioms program_token_revert_is_112
