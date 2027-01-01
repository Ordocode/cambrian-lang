-- Copyright (C) 2025-2026 The Cambrian Authors
-- SPDX-License-Identifier: GPL-3.0-only

-- `numeric_residuals.cam` under `lean.numerics: nat`: signed values are `Int`,
-- bitwise operators two's complement.
import Cambrian.Generated.NumProbeRoutes

open Cambrian Cambrian.Generated

abbrev ctx : MsgCtx := MsgCtx.default
abbrev p : NumProbe.Identity := {}

example : (NumProbe.Routes.neg World.default p ctx 5).2 = -5 := by decide
example : (NumProbe.Routes.signed_sum World.default p ctx 1).2 = -3 := by decide
example : (NumProbe.Routes.signed_sum World.default p ctx (-5)).2 = -21 := by decide
example : (NumProbe.Routes.bits World.default p ctx (-6) 3).2 = -1870 := by decide
example : (NumProbe.Routes.halve World.default p ctx (-7)).2 = -4 := by decide

#eval "numeric residuals nat decided"
