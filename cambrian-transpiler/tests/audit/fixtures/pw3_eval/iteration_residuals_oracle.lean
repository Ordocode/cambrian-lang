-- Copyright (C) 2025-2026 The Cambrian Authors
-- SPDX-License-Identifier: GPL-3.0-only

-- `iteration_residuals.cam` and `iteration_collect.cam` under
-- `lean.numerics: overflow-panic`: the results `P11bIterationResiduals.t.sol`
-- checks on EVM.
import Cambrian.Generated.IterProbeRoutes
import Cambrian.Generated.CollectProbeRoutes

open Cambrian Cambrian.Generated

def panics {α : Type} (code : Nat) : Except ThrowCode α → Bool
  | .error (.panic c) => c == code
  | _ => false

def returns {α : Type} [BEq α] (v : α) : Except ThrowCode (World × α) → Bool
  | .ok (_, a) => a == v
  | .error _ => false

abbrev ctx : MsgCtx := MsgCtx.default
abbrev p : IterProbe.Identity := {}
abbrev q : CollectProbe.Identity := {}

-- put(3, 1), put(1, 2), put(2, 3), drop(3): the key array [3, 1, 2] becomes
-- [2, 1] (the last key fills the removed slot).
def filled : World :=
  let w := IterProbe.Routes.constructor World.default p ctx
  let w := IterProbe.Routes.put w p ctx 3 1
  let w := IterProbe.Routes.put w p ctx 1 2
  IterProbe.Routes.put w p ctx 2 3
def dropped : World := IterProbe.Routes.drop filled p ctx 3

example : (IterProbe.Routes.first_key filled p ctx).2 = 3 := by decide
example : (IterProbe.Routes.key_list filled p ctx).2 = [3, 1, 2] := by decide
example : (IterProbe.Routes.key_list dropped p ctx).2 = [2, 1] := by decide
example : (IterProbe.Routes.first_key dropped p ctx).2 = 2 := by decide
example : (IterProbe.Routes.key_count dropped p ctx).2 = 2 := by decide
example : returns 32 (IterProbe.Routes.value_digits dropped p ctx) = true := by decide
example : returns 2312 (IterProbe.Routes.entry_digits dropped p ctx) = true := by decide
example : returns 306 (IterProbe.Routes.enum_div World.default p ctx [10, 20, 30] 10) = true := by decide
example : panics 0x12 (IterProbe.Routes.enum_div World.default p ctx [10] 0) = true := by decide
example : returns 5 (IterProbe.Routes.take_filter World.default p ctx [1, 5, 7] 2) = true := by decide
example : panics 0x12 (IterProbe.Routes.take_filter World.default p ctx [1] 0) = true := by decide
example : returns [2, 4] (CollectProbe.Routes.doubled World.default q ctx [1, 2]) = true := by decide
example : panics 0x11 (CollectProbe.Routes.doubled World.default q ctx [BitVec.ofNat 256 (2 ^ 255)]) = true := by decide
example : returns [2, 3] (CollectProbe.Routes.halved_firsts World.default q ctx [1, 4, 6, 8] 2) = true := by decide
example : panics 0x12 (CollectProbe.Routes.halved_firsts World.default q ctx [1] 0) = true := by decide

-- `keccakBytes` is opaque: each hash is pinned to the exact ABI bytes EVM
-- hashes (`P11bIterationResiduals.t.sol` checks those bytes and the digests).
def word (n : Nat) : Bytes := abiPackedNat 32 n
def ab : Bytes := [97#8, 98#8] ++ List.replicate 30 0#8
theorem same_hash {a b : Bytes} (h : a = b) : (keccakBytes a == keccakBytes b) = true := h ▸ beq_self_eq_true _

example : (IterProbe.Routes.named_hash World.default p ctx 7 "ab").2
    = keccakBytes (word 0x20 ++ word 7 ++ word 0x40 ++ word 2 ++ ab) := by
  show keccakBytes _ = _; exact congrArg _ (by decide)
example : (IterProbe.Routes.bytes_hash World.default p ctx).2 = keccakBytes (word 0x20 ++ word 2 ++ ab) := by
  show keccakBytes _ = _; exact congrArg _ (by decide)
example : (IterProbe.Routes.pair_hash World.default p ctx 9).2 = true := by
  show (keccakBytes _ == keccakBytes _) = true; exact same_hash (by decide)

#eval "iteration residuals decided"
