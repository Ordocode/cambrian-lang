-- Copyright (C) 2025-2026 The Cambrian Authors
-- SPDX-License-Identifier: GPL-3.0-only

/-
  Regression proofs for the Lean "error-condition reflection" layer.

  Copied into the project generated from `tests/fixtures/lean_reflection.cam`
  and checked by `lean_reflection_proofs_build` (gated on
  `CAMBRIAN_TEST_LEAN_BUILD=1`).

  Route guards (`where` / `from`) are printed inline in the route's `do`
  block, so `simp [cambrian_route_simp]` reflects `(route …).isOk` into the
  route's guards, and `bv_omega` closes the arithmetic. Every route has the
  abstract `Pre := isOk = true` with a `<route>_isOk_iff` theorem.
-/

import Cambrian.Prelude
import Cambrian.Generated.World
import Cambrian.Generated.BankRoutes
import Cambrian.Generated.GateRoutes
import Cambrian.Generated.VaultRoutes

open Cambrian

-- Unphased, single guard: success reflects to the guard.
example (w : Generated.World) (inst : Bank.Identity) (ctx : MsgCtx) (amount : BitVec 128) :
    (Bank.Routes.deposit w inst ctx amount).isOk = true ↔ amount > 0 := by
  simp [cambrian_route_simp]
  bv_omega

-- Unphased, chained guards: success reflects to their conjunction.
example (w : Generated.World) (inst : Bank.Identity) (ctx : MsgCtx) (amount : BitVec 128) :
    (Bank.Routes.withdraw w inst ctx amount).isOk = true
      ↔ amount > 0 ∧ amount ≤ (w.storage.bank inst).m_balance := by
  simp [cambrian_route_simp]
  bv_omega

-- Unphased concrete revert, decided by simp.
example (w : Generated.World) (inst : Bank.Identity) (ctx : MsgCtx) :
    (Bank.Routes.deposit w inst ctx 0).isOk = false := by
  simp [cambrian_route_simp]

-- Phased: both phases' guards, the second over the entry state.
example (w : Generated.World) (inst : Vault.Identity) (ctx : MsgCtx) (amount : BitVec 128) :
    (Vault.Routes.process w inst ctx amount).isOk = true
      ↔ amount > 0 ∧ amount ≤ (w.storage.vault inst).m_cap := by
  simp [cambrian_route_simp]
  bv_omega

-- Phased concrete revert across phases.
example (w : Generated.World) (inst : Vault.Identity) (ctx : MsgCtx) :
    (Vault.Routes.process w inst ctx 0).isOk = false := by
  simp [cambrian_route_simp]

-- `Pre` characterizes success: `isOk_iff` rewrites `isOk` to `Pre`.
example (w : Generated.World) (inst : Bank.Identity) (ctx : MsgCtx) (amount : BitVec 128)
    (h : Bank.Routes.deposit.Pre w inst ctx amount) :
    (Bank.Routes.deposit w inst ctx amount).isOk = true :=
  (Bank.Routes.deposit_isOk_iff w inst ctx amount).mpr h

-- The from-check and the where guard both have to hold.
example (w : Generated.World) (inst : Gate.Identity) (ctx : MsgCtx) (amount : BitVec 128)
    (hsender : ctx.sender = (w.storage.gate inst).m_owner) (hamt : amount > 0) :
    (Gate.Routes.bump w inst ctx amount).isOk = true := by
  simp [cambrian_route_simp, hsender]
  bv_omega

-- `Pre` evaluates on a concrete argument (deposit's guard is `amount > 0`,
-- independent of the world state).
example (w : Generated.World) (inst : Bank.Identity) (ctx : MsgCtx) :
    Bank.Routes.deposit.Pre w inst ctx 5 := by
  simp [Bank.Routes.deposit.Pre, cambrian_route_simp]

-- `Pre` of a phased route expands into the phase guards.
example (w : Generated.World) (inst : Vault.Identity) (ctx : MsgCtx) :
    ¬ Vault.Routes.process.Pre w inst ctx 0 := by
  simp [Vault.Routes.process.Pre, cambrian_route_simp]
