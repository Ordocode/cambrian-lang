-- Copyright (C) 2025-2026 The Cambrian Authors
-- SPDX-License-Identifier: GPL-3.0-only

-- `numeric_residuals.cam` under `lean.numerics: overflow-panic`: the results
-- `P11bNumericResiduals.t.sol` checks on EVM.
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

example : panics 0x11 (NumProbe.Routes.neg World.default p ctx (i64 (minInt 64))) = true := by decide
example : returns (i64 (-5)) (NumProbe.Routes.neg World.default p ctx 5) = true := by decide
example : panics 0x11 (NumProbe.Routes.to_unsigned World.default p ctx (i64 (-1))) = true := by decide
example : returns 7 (NumProbe.Routes.to_unsigned World.default p ctx 7) = true := by decide
example : panics 0x11 (NumProbe.Routes.to_signed World.default p ctx (BitVec.ofNat 64 (2 ^ 63))) = true := by decide
example : returns 5 (NumProbe.Routes.to_signed World.default p ctx 5) = true := by decide
example : panics 0x11 (NumProbe.Routes.narrow World.default p ctx 200) = true := by decide
example : panics 0x11 (NumProbe.Routes.narrow World.default p ctx (i64 (-129))) = true := by decide
example : returns (BitVec.ofInt 8 (-100)) (NumProbe.Routes.narrow World.default p ctx (i64 (-100))) = true := by decide
example : panics 0x11 (NumProbe.Routes.quotient World.default p ctx (i64 (minInt 64)) (i64 (-1))) = true := by decide
example : panics 0x12 (NumProbe.Routes.quotient World.default p ctx 1 0) = true := by decide
example : returns (i64 (-3)) (NumProbe.Routes.quotient World.default p ctx (i64 (-7)) 2) = true := by decide
example : returns 5 (NumProbe.Routes.magnitude World.default p ctx (i64 (-5))) = true := by decide
example : panics 0x11 (NumProbe.Routes.last_index World.default p ctx []) = true := by decide
example : returns 1 (NumProbe.Routes.last_index World.default p ctx [1, 2]) = true := by decide
example : returns 3 (NumProbe.Routes.count_byte World.default p ctx [1, 2, 3]) = true := by decide
example : panics 0x11 (NumProbe.Routes.index_of_signed World.default p ctx (i64 (-1))) = true := by decide
example : returns 4 (NumProbe.Routes.index_of_signed World.default p ctx 4) = true := by decide
example : returns (i64 (-3)) (NumProbe.Routes.signed_sum World.default p ctx 1) = true := by decide
example : returns (i64 (-21)) (NumProbe.Routes.signed_sum World.default p ctx (i64 (-5))) = true := by decide
example : returns (i64 (-1870)) (NumProbe.Routes.bits World.default p ctx (i64 (-6)) 3) = true := by decide
example : (NumProbe.Routes.halve World.default p ctx (i64 (-7))).2 = i64 (-4) := by decide

#eval "numeric residuals decided"
