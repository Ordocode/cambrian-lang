-- Copyright (C) 2025-2026 The Cambrian Authors
-- SPDX-License-Identifier: GPL-3.0-only

-- `format_residuals.cam` under `lean.numerics: overflow-panic`: the strings
-- `P11bFormatResiduals.t.sol` checks on EVM.
import Cambrian.Generated.FormatProbeRoutes

open Cambrian Cambrian.Generated

abbrev ctx : MsgCtx := MsgCtx.default
abbrev p : FormatProbe.Identity := {}

example : (FormatProbe.Routes.plain World.default p ctx 0).2 = "0" := by decide
example : (FormatProbe.Routes.plain World.default p ctx (BitVec.allOnes 256)).2
    = "115792089237316195423570985008687907853269984665640564039457584007913129639935" := by decide
example : (FormatProbe.Routes.signed World.default p ctx (-5)).2 = "x-5" := by decide
example : (FormatProbe.Routes.padded World.default p ctx (-5)).2 = "-00005" := by decide
example : (FormatProbe.Routes.padded World.default p ctx 0).2 = "000000" := by decide
example : (FormatProbe.Routes.padded World.default p ctx 1234567).2 = "1234567" := by decide
example : (FormatProbe.Routes.spaced World.default p ctx (-42)).2 = "[  -42]" := by decide
example : (FormatProbe.Routes.around World.default p ctx 7).2 = "[000007] wei" := by decide
example : (FormatProbe.Routes.suffix World.default p ctx (BitVec.intMin 128)).2
    = "-170141183460469231731687303715884105728 q" := by decide
example : (FormatProbe.Routes.pair World.default p ctx 1 (-2)).2 = "1,-02" := by decide
example : (FormatProbe.Routes.text World.default p ctx "é").2 = "<é   |é>" := by decide
example : (FormatProbe.Routes.text World.default p ctx "abcdef").2 = "<abcdef|abcdef>" := by decide
example : (FormatProbe.Routes.named (FormatProbe.Routes.set_name World.default p ctx "bob") p ctx 3).2
    = "bob#3" := by decide
example : (FormatProbe.Routes.braces World.default p ctx 9).2 = "{9}" := by decide
example : (FormatProbe.Routes.bare World.default p ctx).2 = "none" := by decide

#eval "format residuals decided"
