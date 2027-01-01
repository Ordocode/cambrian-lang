-- Copyright (C) 2025-2026 The Cambrian Authors
-- SPDX-License-Identifier: GPL-3.0-only

-- The four `test` blocks of `nested_map_pure_fn.cam`, decided on the generated routes.
import Cambrian.Generated.AllowancesRoutes

open Cambrian.Generated

abbrev ctx : Cambrian.MsgCtx := Cambrian.MsgCtx.default
abbrev inst : Allowances.Identity := {}
abbrev w0 : World := World.withAllowances World.default inst Allowances.State.default
abbrev w1 : World := Allowances.Routes.approve w0 inst ctx 7 42

example : (Allowances.Routes.mine w1 inst ctx 7).snd = 42 := by decide

example :
    (Allowances.Routes.chosen (Allowances.Routes.setDefault w1 inst ctx 7 5) inst ctx ctx.sender 7 false).snd
      = 5 := by decide

example : (Allowances.Routes.heldBy w1 inst ctx ctx.sender 8).snd = false := by decide

example : (Allowances.Routes.heldBy w1 inst ctx ctx.sender 7).snd = true := by decide

example : (Allowances.Routes.amountOf w1 inst ctx ctx.sender 7).snd = 42 := by decide
