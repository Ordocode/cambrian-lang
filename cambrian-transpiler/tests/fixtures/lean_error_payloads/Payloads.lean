-- Copyright (C) 2025-2026 The Cambrian Authors
-- SPDX-License-Identifier: GPL-3.0-only

import Cambrian.Generated.BoxSpec
import Cambrian.Generated.GateSpec
open Cambrian

def errOf {α} (r : RouteResult α) : Option ThrowCode := match r with | .error e => some e | .ok _ => none

def s0 : Box.State := { m_xs := [5, 6], m_small := 200, m_q := 0 }
def w0 := Cambrian.Generated.World.withBox Cambrian.Generated.World.default {} s0

example : errOf (Box.Routes.bump w0 {} MsgCtx.default 11)
    = some (.custom "TooBig" [.unsigned 64 10, .unsigned 64 11]) := by decide
example : errOf (Box.Routes.bump w0 {} MsgCtx.default 11)
    ≠ some (.custom "TooBig" [.unsigned 64 10, .unsigned 64 12]) := by decide
example : errOf (Box.Routes.agg w0 {} MsgCtx.default 3)
    = some (.custom "Agg" [.record "Pt" 2, .unsigned 64 3, .unsigned 64 1, .list 2,
        .unsigned 64 5, .unsigned 64 6, .variant "Kind" 1, .text "no", .optionNone]) := by decide
example : errOf (Box.Routes.bad w0 {} MsgCtx.default 5)
    = some (.custom "Bad" [.unsigned 64 5, .address 0, .boolean true, .signed 32 (-3),
        .fixedBytes 32 7, .unsigned 256 5]) := by decide
example : errOf (Box.Routes.sh w0 {} MsgCtx.default (.line 9))
    = some (.custom "Sh" [.variant "Shape" 1, .unsigned 64 9]) := by decide
example : errOf (Box.Routes.act w0 {} MsgCtx.default 5)
    = some (.custom "TooBig" [.unsigned 64 3, .unsigned 64 5]) := by decide
example : errOf (Box.Routes.plain w0 {} MsgCtx.default 5) = some (.custom "Plain" []) := by decide
example : errOf (Box.Routes.add w0 {} MsgCtx.default 100)
    = some (.panic 0x11) := by decide
example : errOf (Box.Routes.div w0 {} MsgCtx.default 0)
    = some (.panic 0x12) := by decide

-- `expect throw Name(args)`: the generated test statements hold.
example : type_of% @Box.Spec.Tests.too_big := by
  -- C50: the spec starts with the init route (`w` is the world after it).
  intro ctx inst w₀ w
  have e : errOf (Box.Routes.bump w inst ctx 11) = some (.custom "TooBig" [.unsigned 64 10, .unsigned 64 11]) := by decide
  split <;> simp_all [errOf]
example : type_of% @Box.Spec.Tests.shape := by
  -- C50: the spec starts with the init route (`w` is the world after it).
  intro ctx inst w₀ w
  have e : errOf (Box.Routes.sh w inst ctx (.line 9)) = some (.custom "Sh" [.variant "Shape" 1, .unsigned 64 9]) := by decide
  split <;> simp_all [errOf]
example : type_of% @Box.Spec.Tests.plain := by
  -- C50: the spec starts with the init route (`w` is the world after it).
  intro ctx inst w₀ w
  have e : errOf (Box.Routes.plain w inst ctx 5) = some (.custom "Plain" []) := by decide
  split <;> simp_all [errOf]
example : type_of% @Box.Spec.Tests.agg := by
  -- C50: the spec starts with the init route (`w` is the world after it).
  intro ctx inst w₀ w
  have e : errOf (Box.Routes.agg w inst ctx 3) = some (.custom "Agg" [.record "Pt" 2, .unsigned 64 3, .unsigned 64 1,
      .list 0, .variant "Kind" 1, .text "no", .optionNone]) := by decide
  split <;> simp_all [errOf]

-- `expect panic 0x11`: the second call overflows `u8`.
example : type_of% @Box.Spec.Tests.overflow := by
  -- C50: the spec starts with the init route (`w` is the world after it).
  intro ctx inst w₀ w
  have e1 : errOf (Box.Routes.addw w inst ctx 200) = none := by decide
  have e : errOf (Box.Routes.addw w inst ctx 200 >>= fun w => Box.Routes.addw w inst ctx 100) = some (.panic 0x11) := by decide
  split
  · simp_all [errOf]
  · rename_i w' h
    simp only [h, bind, Except.bind] at e
    split <;> simp_all [errOf]

-- `expect throw Name(args)` after an init call.
example : type_of% @Gate.Spec.Tests.init := by
  intro ctx inst w
  have e : errOf (Gate.Routes.constructor w inst ctx 300) = some (.custom "TooMany" [.unsigned 64 100, .unsigned 64 300]) := by decide
  split <;> simp_all [errOf]
