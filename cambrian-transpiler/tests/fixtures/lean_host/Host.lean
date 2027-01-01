-- Copyright (C) 2025-2026 The Cambrian Authors
-- SPDX-License-Identifier: GPL-3.0-only

import Cambrian.Generated.VaultSpec
open Cambrian Cambrian.Generated

-- `bump` calls nothing outside the program: it takes no host.
example (w : World) (inst : Vault.Identity) (ctx : MsgCtx) : World := Vault.Routes.bump w inst ctx

-- `raw_transfers: unreachable` constrains foreign code only: under `Respects`,
-- `tip` to an address no live program instance holds never succeeds.
example (host : Host) (h : host.Respects) (w : World) (inst : Vault.Identity) (ctx : MsgCtx)
    (to : Address) (hf : World.claimed w to = false) :
    (Vault.Routes.tip host w inst ctx to).isOk = false := by
  obtain ⟨_, _, _, hraw, _, _⟩ := h
  have hf' : World.claimed (Cambrian.WorldState.logCall w
      { depth := ctx.depth, source := Vault.address inst, target := to, value := BitVec.ofNat 256 1,
        kind := Call.raw }) to = false := by
    simpa [World.claimed, Cambrian.WorldState.logCall] using hf
  simp only [Vault.Routes.tip, hf', Bool.false_eq_true, if_false]
  split <;> simp_all [cambrian_except_simp, Except.isOk, Except.toBool]

-- A live program instance at `to` is program code: `tip` goes to
-- `rawInProgram`, which `Respects` leaves free (`havoc_all`), so it can succeed.
def tipHost : Host :=
  { (default : Host) with
    raw := (fun _ _ _ => .error (Cambrian.ThrowCode.ofNat 90006))
    rawInProgram := (fun w _ _ => .ok w) }

example : tipHost.Respects := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
    simp_all [tipHost, default, Cambrian.WorldState.AppendsTo]

example : (Vault.Routes.tip tipHost
    { World.default with storage := { Storage.default with pool_live := [{}] }, balances := fun _ => 1#256 }
    {} Cambrian.MsgCtx.default (Pool.address {})).isOk = true := by
  simp only [Vault.Routes.tip, World.claimed, Cambrian.WorldState.logCall, Storage.default, World.default]
  by_cases h : Vault.address {} = Pool.address {} <;>
    simp [h, tipHost, Cambrian.WorldState.transfer, bind, Except.bind, pure, Except.pure, Except.isOk,
      Except.toBool]

-- `nondet` (the default for the view `balanceOf`): `held` changes no storage.
example (host : Host) (h : host.Respects) (w : World) (inst : Vault.Identity) (ctx : MsgCtx)
    (who : Address) (p : World × Nat) (hp : Vault.Routes.held host w inst ctx who = .ok p) :
    p.1.storage = w.storage := by
  obtain ⟨hbal, _, _, _, _, _⟩ := h
  simp only [Vault.Routes.held, bind, Except.bind, pure, Except.pure] at hp
  split at hp
  · cases hp
  · rename_i q hq
    cases hp
    rw [hbal _ _ _ _ q.1 q.2 hq]
    rfl

-- `Token.transfer: havoc_others`: when `pay` succeeds, the program's storage
-- is what it was. (The generated test `pay keeps the vault` also asserts that
-- the call succeeds, which no summary but `nondet` guarantees: the host may
-- revert.)
example (host : Host) (h : host.Respects) (w w' : World) (inst : Vault.Identity) (ctx : MsgCtx)
    (to : Address) (amount : Nat) (hp : Vault.Routes.pay host w inst ctx to amount = .ok w') :
    w'.storage = w.storage := by
  obtain ⟨_, htr, _, _, _, _⟩ := h
  simp only [Vault.Routes.pay, bind, Except.bind, pure, Except.pure] at hp
  split at hp
  · cases hp
  · rename_i w₁ hw
    cases hp
    rw [(htr _ _ _ _ _ _ hw).2.1]
    rfl
