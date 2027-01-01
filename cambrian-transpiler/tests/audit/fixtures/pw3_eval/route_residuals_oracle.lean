-- Copyright (C) 2025-2026 The Cambrian Authors
-- SPDX-License-Identifier: GPL-3.0-only

-- `route_residuals.cam` and `route_residuals_nested.cam` under
-- `lean.numerics: overflow-panic`: the results `P11bRouteResiduals.t.sol`
-- checks on EVM (the inner-map length is Lean only).
import Cambrian.Generated.RouteProbeRoutes
import Cambrian.Generated.NestedLenRoutes

open Cambrian Cambrian.Generated

def returns {α : Type} [BEq α] (v : α) : Except ThrowCode (World × α) → Bool
  | .ok (_, a) => a == v
  | .error _ => false

def seen : Event → BitVec 64 × U256
  | .RouteProbe_Seen k v => (k, v)

def log (w : World) : List (BitVec 64 × U256) := w.events.map seen

abbrev ctx : MsgCtx := MsgCtx.default
abbrev p : RouteProbe.Identity := {}
abbrev q : NestedLen.Identity := {}

-- A `var` captured in a branch that did not run reads as zero.
example : returns 21000 (RouteProbe.Routes.pick World.default p ctx 20) = true := by decide
example : returns 106 (RouteProbe.Routes.pick World.default p ctx 5) = true := by decide
example : returns 21 (RouteProbe.Routes.maybe World.default p ctx 20) = true := by decide
example : returns 0 (RouteProbe.Routes.maybe World.default p ctx 5) = true := by decide

-- put(3, 1), put(1, 2), put(2, 3), drop(3): the key array is [2, 1]; add(7),
-- add(8) fill the storage `Vec`.
def filled : World :=
  let w := RouteProbe.Routes.constructor World.default p ctx
  let w := RouteProbe.Routes.put w p ctx 3 1
  let w := RouteProbe.Routes.put w p ctx 1 2
  let w := RouteProbe.Routes.put w p ctx 2 3
  let w := RouteProbe.Routes.drop w p ctx 3
  let w := RouteProbe.Routes.add w p ctx 7
  RouteProbe.Routes.add w p ctx 8

example : log (RouteProbe.Routes.walk filled p ctx) = [(2, 3), (1, 2)] := by decide
example : log (RouteProbe.Routes.walk_keys filled p ctx) = [(2, 0), (1, 0)] := by decide
example : log (RouteProbe.Routes.walk_values filled p ctx) = [(0, 3), (0, 2)] := by decide
example : log (RouteProbe.Routes.walk_vec filled p ctx) = [(1, 7), (1, 8)] := by decide

def atBlock : World := { World.default with block := { World.default.block with number := 5, chainId := 31337 } }
example : returns 10 (RouteProbe.Routes.blk atBlock p ctx) = true := by decide
example : (RouteProbe.Routes.chain atBlock p ctx).2 = 31337 := by decide

-- set_span(30, 10): the `diff` transform binds the parameters as (b, a).
def spanned : World :=
  match RouteProbe.Routes.set_span filled p ctx 30 10 with
  | .ok w => w
  | .error _ => World.default
example : returns 20 (RouteProbe.Routes.span_width spanned p ctx) = true := by decide
example : (RouteProbe.Routes.span_marks spanned p ctx).2 = 3 := by decide
example : (RouteProbe.Routes.get_diff spanned p ctx).2 = 290 := by decide
example : returns 14 (RouteProbe.Routes.k World.default p ctx) = true := by decide

-- set(a, 1, 5), set(a, 2, 6), set(a, 1, 7), unset(a, 2).
def a : Address := 7
def b : Address := 8
def nested : World :=
  let w := NestedLen.Routes.constructor World.default q ctx
  let w := NestedLen.Routes.set w q ctx a 1 5
  let w := NestedLen.Routes.set w q ctx a 2 6
  NestedLen.Routes.set w q ctx a 1 7
example : (NestedLen.Routes.count nested q ctx a).2 = 2 := by decide
example : (NestedLen.Routes.count (NestedLen.Routes.unset nested q ctx a 2) q ctx a).2 = 1 := by decide
example : (NestedLen.Routes.count nested q ctx b).2 = 0 := by decide
example : (NestedLen.Routes.empty nested q ctx b).2 = true := by decide
example : (NestedLen.Routes.empty nested q ctx a).2 = false := by decide

#eval "route residuals decided"
