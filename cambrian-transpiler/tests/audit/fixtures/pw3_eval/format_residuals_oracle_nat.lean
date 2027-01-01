-- Copyright (C) 2025-2026 The Cambrian Authors
-- SPDX-License-Identifier: GPL-3.0-only

-- `format_residuals.cam` under `lean.numerics: nat` (signed values are `Int`).
import Cambrian.Generated.FormatProbeRoutes

open Cambrian Cambrian.Generated

abbrev ctx : MsgCtx := MsgCtx.default
abbrev p : FormatProbe.Identity := {}

example : (FormatProbe.Routes.plain World.default p ctx 42).2 = "42" := by decide
example : (FormatProbe.Routes.signed World.default p ctx (-5)).2 = "x-5" := by decide
example : (FormatProbe.Routes.padded World.default p ctx (-5)).2 = "-00005" := by decide
example : (FormatProbe.Routes.spaced World.default p ctx (-42)).2 = "[  -42]" := by decide
example : (FormatProbe.Routes.around World.default p ctx 7).2 = "[000007] wei" := by decide
example : (FormatProbe.Routes.pair World.default p ctx 1 (-2)).2 = "1,-02" := by decide

#eval "format residuals decided under nat"
