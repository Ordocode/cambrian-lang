-- Copyright (C) 2025-2026 The Cambrian Authors
-- SPDX-License-Identifier: GPL-3.0-only

-- `record_default.cam` on Lean: the results `P11bRecordDefault.t.sol` checks
-- on EVM. `{}` where a record is expected is the record's default value.
import Cambrian.Generated.DefaultsRoutes

open Cambrian Cambrian.Generated

abbrev ctx : MsgCtx := MsgCtx.default
abbrev d : Defaults.Identity := {}

def w0 : World := Defaults.Routes.constructor World.default d ctx

-- `{}` as a pure-function argument and as a nested record field.
example : (Defaults.Routes.fresh w0 d ctx).2 = true := by decide
example : (Defaults.Routes.fresh_weight w0 d ctx).2 = 0 := by decide
example : (Defaults.Routes.inner w0 d ctx).2 = true := by decide

-- The member reset `in reset() => {}`.
example : (Defaults.Routes.stored w0 d ctx).2 = 10 := by decide
example : (Defaults.Routes.stored_default w0 d ctx).2 = false := by decide
def w_set : World := Defaults.Routes.set w0 d ctx 4
example : (Defaults.Routes.stored w_set d ctx).2 = 4 := by decide
def w_reset : World := Defaults.Routes.reset w_set d ctx
example : (Defaults.Routes.stored w_reset d ctx).2 = 0 := by decide
example : (Defaults.Routes.stored_default w_reset d ctx).2 = true := by decide

-- An empty write to a `Vec<record>` member.
example : (Defaults.Routes.count w0 d ctx).2 = 0 := by decide
def w_two : World := Defaults.Routes.add (Defaults.Routes.add w0 d ctx 1) d ctx 2
example : (Defaults.Routes.count w_two d ctx).2 = 2 := by decide
def w_drop : World := Defaults.Routes.drop w_two d ctx
example : (Defaults.Routes.count w_drop d ctx).2 = 0 := by decide
example : (Defaults.Routes.count (Defaults.Routes.add w_drop d ctx 3) d ctx).2 = 1 := by decide

#eval IO.println "record default decided"
