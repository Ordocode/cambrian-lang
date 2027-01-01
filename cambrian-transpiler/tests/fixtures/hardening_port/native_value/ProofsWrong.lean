-- Copyright (C) 2025-2026 The Cambrian Authors
-- SPDX-License-Identifier: GPL-3.0-only

import Cambrian.Generated.SeatsSpec

-- The negation of every statement generated from WrongNativeValue.cam.

example : ¬ type_of% @Seats.Spec.Tests.book_succeeds_with_value := id
example : ¬ type_of% @Seats.Spec.Tests.the_guard_answers_first :=
  fun h => absurd (show Cambrian.ThrowCode.ofNat 90005 = .ofNat 101 from h) (by decide)
example : ¬ type_of% @Seats.Spec.Tests.bump_succeeds_with_value := id
example : ¬ type_of% @Seats.Spec.Tests.free_answers_with_value := id
example : ¬ type_of% @Seats.Spec.Properties.any_value_books := fun h => h 1
example : ¬ type_of% @Seats.Spec.Properties.any_context_value_books := fun h => h 1
