-- Copyright (C) 2025-2026 The Cambrian Authors
-- SPDX-License-Identifier: GPL-3.0-only

-- C1 on Lean: which failure a route reports, decided on the generated routes
-- of `evaluation_order_routes.cam` (`lean.numerics: overflow-panic`).
import Cambrian.Generated.StrictProbeRoutes
import Cambrian.Generated.IterationProbeRoutes

open Cambrian Cambrian.Generated

def panics {α : Type} (code : Nat) : Except ThrowCode α → Bool
  | .error (.panic c) => c == code
  | _ => false

def returns {α : Type} [BEq α] (v : α) : Except ThrowCode (World × α) → Bool
  | .ok (_, a) => a == v
  | .error _ => false

abbrev ctx : MsgCtx := MsgCtx.default
abbrev strict : StrictProbe.Identity := {}
abbrev iter : IterationProbe.Identity := {}

-- Strict operands: `(0, 1)` fails both, and the left one wins.
example : panics 0x12 (StrictProbe.Routes.binary World.default strict ctx 0 1) = true := by decide
example : panics 0x11 (StrictProbe.Routes.binary World.default strict ctx 1 1) = true := by decide
example : returns 256 (StrictProbe.Routes.binary World.default strict ctx 1 0) = true := by decide
example : panics 0x12 (StrictProbe.Routes.record_fields World.default strict ctx 0 1) = true := by decide
example : panics 0x11 (StrictProbe.Routes.record_fields World.default strict ctx 1 1) = true := by decide
example : returns 256 (StrictProbe.Routes.record_fields World.default strict ctx 1 0) = true := by decide
example : panics 0x12 (StrictProbe.Routes.tuple_slots World.default strict ctx 0 1) = true := by decide
example : panics 0x11 (StrictProbe.Routes.tuple_slots World.default strict ctx 1 1) = true := by decide
example : returns 256 (StrictProbe.Routes.tuple_slots World.default strict ctx 1 0) = true := by decide
example : panics 0x12 (StrictProbe.Routes.payload World.default strict ctx 0 1) = true := by decide
example : panics 0x11 (StrictProbe.Routes.payload World.default strict ctx 1 1) = true := by decide
example : returns 256 (StrictProbe.Routes.payload World.default strict ctx 1 0) = true := by decide
example : panics 0x12 (StrictProbe.Routes.math World.default strict ctx 0 1) = true := by decide
example : panics 0x11 (StrictProbe.Routes.math World.default strict ctx 1 1) = true := by decide
example : returns 255 (StrictProbe.Routes.math World.default strict ctx 1 0) = true := by decide

-- `&&` / `||` run the right operand only when it decides the result.
example : returns true (StrictProbe.Routes.lazy_and World.default strict ctx false 1) = true := by decide
example : panics 0x11 (StrictProbe.Routes.lazy_and World.default strict ctx true 1) = true := by decide
example : returns false (StrictProbe.Routes.lazy_and World.default strict ctx true 0) = true := by decide
example : returns true (StrictProbe.Routes.lazy_or World.default strict ctx true 1) = true := by decide
example : panics 0x11 (StrictProbe.Routes.lazy_or World.default strict ctx false 1) = true := by decide
example : returns true (StrictProbe.Routes.lazy_or World.default strict ctx false 0) = true := by decide

-- `take(n)`: the count runs once, before traversal and before the initializer;
-- a reached limit stops earlier stages; each `take` counts on its own.
example : panics 0x12 (IterationProbe.Routes.take_empty World.default iter ctx [] 0) = true := by decide
example : returns 0 (IterationProbe.Routes.take_empty World.default iter ctx [] 1) = true := by decide
example : returns 0 (IterationProbe.Routes.take_zero World.default iter ctx 0) = true := by decide
example : returns 3 (IterationProbe.Routes.take_twice World.default iter ctx) = true := by decide
example : returns 2 (IterationProbe.Routes.take_filtered World.default iter ctx) = true := by decide
example : panics 0x12 (IterationProbe.Routes.take_before_init World.default iter ctx 0 1) = true := by decide
example : panics 0x11 (IterationProbe.Routes.take_before_init World.default iter ctx 1 1) = true := by decide
example : returns 256 (IterationProbe.Routes.take_before_init World.default iter ctx 1 0) = true := by decide

-- Every stage and the body run on one element before the next: the body's
-- overflow on the first element wins over the map's division by zero on the
-- second.
example : panics 0x11 (IterationProbe.Routes.element_order World.default iter ctx (BitVec.allOnes 256)) = true := by decide
example : panics 0x12 (IterationProbe.Routes.element_order World.default iter ctx 0) = true := by decide

#eval "C1 order decided"
