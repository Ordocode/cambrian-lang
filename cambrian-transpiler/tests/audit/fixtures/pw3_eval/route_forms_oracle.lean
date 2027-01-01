-- Copyright (C) 2025-2026 The Cambrian Authors
-- SPDX-License-Identifier: GPL-3.0-only

-- `route_forms.cam` under `lean.numerics: overflow-panic`: the results
-- `P11bRouteForms.t.sol` checks on EVM.
import Cambrian.Generated.FormProbeRoutes

open Cambrian Cambrian.Generated

def throws {α : Type} (code : Nat) : Except ThrowCode α → Bool
  | .error (.ofNat c) => c == code
  | _ => false

def returns {α : Type} [BEq α] (v : α) : Except ThrowCode (World × α) → Bool
  | .ok (_, a) => a == v
  | .error _ => false

def ok : Except ThrowCode World → World
  | .ok w => w
  | .error _ => World.default

abbrev ctx : MsgCtx := MsgCtx.default
abbrev p : FormProbe.Identity := {}

def w0 : World := FormProbe.Routes.constructor World.default p ctx

-- bump(3), bump(10): `twice` reads the entry `m_n`, the transform adds
-- @inc(x) + @inc(m_n).
def bumped : World := ok (FormProbe.Routes.bump (ok (FormProbe.Routes.bump w0 p ctx 3)) p ctx 10)
example : (FormProbe.Routes.n bumped p ctx).2 = 17 := by decide
example : throws 1 (FormProbe.Routes.bump bumped p ctx 0) = true := by decide
example : throws 2 (FormProbe.Routes.bump bumped p ctx 50) = true := by decide

-- put(a, 5), put(a, 2): `^m_map[k]` is the committed entry; clear() resets
-- the storage `Vec`, put(b, 1) pushes again.
def a : Address := 7
def b : Address := 8
def put2 : World := FormProbe.Routes.put (FormProbe.Routes.put w0 p ctx a 5) p ctx a 2
example : (FormProbe.Routes.snap put2 p ctx).2 = 2 := by decide
example : (FormProbe.Routes.size put2 p ctx).2 = 2 := by decide
def cleared : World := FormProbe.Routes.clear put2 p ctx
example : (FormProbe.Routes.size cleared p ctx).2 = 0 := by decide
def again : World := FormProbe.Routes.put cleared p ctx b 1
example : (FormProbe.Routes.size again p ctx).2 = 1 := by decide
example : (FormProbe.Routes.snap again p ctx).2 = 1 := by decide

-- sum([1, 3, 5]) keeps `*x > 2` and folds `a + *x`.
example : (FormProbe.Routes.total (ok (FormProbe.Routes.sum w0 p ctx [1, 3, 5])) p ctx).2 = 8 := by decide

-- lib(1, 2, 3): M.add3 = 10, a.add(b) = 3, M::add(a, M::K) = 8, c.mul(c) = 9.
example : returns 30 (FormProbe.Routes.libs (ok (FormProbe.Routes.lib w0 p ctx 1 2 3)) p ctx) = true := by decide
example : throws 3 (FormProbe.Routes.lib w0 p ctx 0 2 3) = true := by decide
example : throws 4 (FormProbe.Routes.lib w0 p ctx 500 500 1) = true := by decide

#eval "route forms decided"
