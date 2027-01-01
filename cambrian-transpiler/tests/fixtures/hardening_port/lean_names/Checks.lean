-- Copyright (C) 2025-2026 The Cambrian Authors
-- SPDX-License-Identifier: GPL-3.0-only

import Cambrian
open Cambrian.Generated

-- Keyword-named fields, parameters, lets and library functions keep their values.
example : (Pure.keywordValue 2 3 4).until_ = 2 := by decide
example : (Pure.keywordValue 2 3 4).until_' = 5 := by decide
example : (Pure.keywordValue 2 3 4).unless_ = 9 := by decide
example : Pure.localKeywordValue 17 = 17 := by decide
example : Pure.keywordLibrary 23 = 23 := by decide

-- `Foo` and `foo` are distinct constructors.
example : Pure.score (Pure.make 7 true) = 7 := by decide
example : Pure.score (Pure.make 7 false) = 107 := by decide

-- Program-scope `Ordering` / `Stream` are the source's types.
example : Pure.amountOf ({ amount := 7, order := Types.Ordering.high } : Types.Stream) = 8 := by decide

-- `trace::length` reads the trace accumulator, not the action argument `acc`.
example (w inst ctx) :
    TraceArgument.Spec.Invariants.trace_versus_source.stepValid w inst ctx { len := 0 }
      (.store { len := 99 }) = true := rfl
example (w inst ctx) :
    TraceArgument.Spec.Invariants.trace_versus_source.stepValid w inst ctx { len := 10 }
      (.store { len := 0 }) = false := rfl

-- Action arguments named `s` / `w` / `inst` / `inst_left` reach the route, and the
-- route still runs on the generated world and identity.
example (w inst ctx) :
    ActionContext.Spec.Invariants.source_context_parameters.step w inst ctx (.store 1 2 3)
      = ActionContext.Routes.store w inst ctx 1 2 3 := rfl
example (w ctx l r) :
    Holder.Spec.Invariants.instance_capture.step w ctx l r (.left_store 3)
      = Holder.Routes.store w l ctx 3 := rfl

-- `a.b_c` and `a_b.c` are distinct actions on their own instances.
example (w ctx a b) :
    First.Spec.Invariants.distinct_actions.step w ctx a b (.a_b_c 5) = First.Routes.b_c w a ctx 5 := rfl
example (w ctx a b) :
    First.Spec.Invariants.distinct_actions.step w ctx a b (.a_b_c_1 5) = Second.Routes.c w b ctx 5 := rfl
