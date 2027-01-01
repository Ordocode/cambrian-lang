-- Copyright (C) 2025-2026 The Cambrian Authors
-- SPDX-License-Identifier: GPL-3.0-only

-- `numeric_residuals.cam` under `lean.numerics: overflow-wrap`: arithmetic
-- wraps, explicit casts stay checked.
import Cambrian.Generated.NumProbeRoutes

open Cambrian Cambrian.Generated

def panics {α : Type} (code : Nat) : Except ThrowCode α → Bool
  | .error (.panic c) => c == code
  | _ => false

def returns {α : Type} [BEq α] (v : α) : Except ThrowCode (World × α) → Bool
  | .ok (_, a) => a == v
  | .error _ => false

abbrev ctx : MsgCtx := MsgCtx.default
abbrev p : NumProbe.Identity := {}
abbrev i64 (v : Int) : BitVec 64 := BitVec.ofInt 64 v

example : (NumProbe.Routes.neg World.default p ctx (i64 (minInt 64))).2 = i64 (minInt 64) := by decide
example : (NumProbe.Routes.last_index World.default p ctx []).2 = 2 ^ 256 - 1 := by decide
example : panics 0x11 (NumProbe.Routes.index_of_signed World.default p ctx (i64 (-1))) = true := by decide
example : panics 0x11 (NumProbe.Routes.to_unsigned World.default p ctx (i64 (-1))) = true := by decide
example : (NumProbe.Routes.signed_sum World.default p ctx (i64 (-5))).2 = i64 (-21) := by decide
example : (NumProbe.Routes.bits World.default p ctx (i64 (-6)) 3).2 = i64 (-1870) := by decide

#eval "numeric residuals wrap decided"
