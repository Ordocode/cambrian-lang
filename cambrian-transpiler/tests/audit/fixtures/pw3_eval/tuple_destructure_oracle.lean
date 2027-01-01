-- Copyright (C) 2025-2026 The Cambrian Authors
-- SPDX-License-Identifier: GPL-3.0-only

-- `tuple_destructure.cam` on Lean: the results `P11bTupleDestructure.t.sol`
-- checks on EVM.
import Cambrian.Generated.DestructureRoutes

open Cambrian Cambrian.Generated

abbrev ctx : MsgCtx := MsgCtx.default
abbrev d : Destructure.Identity := {}

def w0 : World := Destructure.Routes.constructor World.default d ctx

example : (Destructure.Routes.dm w0 d ctx 17 5).2 = 3002 := by decide
example : (Destructure.Routes.dm_wild w0 d ctx 17 5).2 = 3 := by decide
example : (Destructure.Routes.mm w0 d ctx 9 4).2 = 5 := by decide
example : (Destructure.Routes.mm w0 d ctx 4 9).2 = 5 := by decide

def who : Address := 0xBEEF
example : (Destructure.Routes.lib w0 d ctx who 7).2 = 7 := by decide
example : (Destructure.Routes.lib w0 d ctx who 0).2 = 0 := by decide
example : (Destructure.Routes.lib_dot w0 d ctx who 7).2 = who := by decide

#eval IO.println "tuple destructure decided"
