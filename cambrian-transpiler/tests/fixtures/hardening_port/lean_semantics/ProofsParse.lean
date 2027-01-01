-- Copyright (C) 2025-2026 The Cambrian Authors
-- SPDX-License-Identifier: GPL-3.0-only

import Cambrian.Generated.Pure

open Cambrian.Generated.Pure

example : parse8 "12" = 12 := by decide
example : parse8 "255" = 255 := by decide
example : parse8 "256" = 0 := by decide
example : parse16 "65535" = 65535 := by decide
example : parse16 "1000" = 1000 := by decide
example : parse16hex "0x1f" = 31 := by decide
example : parse16hex "ff0" = 4080 := by decide
