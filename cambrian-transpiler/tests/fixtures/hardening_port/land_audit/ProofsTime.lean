-- Copyright (C) 2025-2026 The Cambrian Authors
-- SPDX-License-Identifier: GPL-3.0-only

import Cambrian.Generated.ClockSpec
open Cambrian.Generated

namespace Clock.Spec.Invariants.single
def w0 : World := World.withClock World.default {} Clock.State.default
-- The action's own advanceTime(17) runs before `touch` reads the clock.
example : ((step w0 {} Cambrian.MsgCtx.default .touch).1.storage.clock {}).m_last = 17 := by decide
example : (step w0 {} Cambrian.MsgCtx.default .touch).1.block.number = 1 := by decide
-- Skipped (d > 5): the warp written before `skip if` persists, the one after it does not.
example : (step w0 {} Cambrian.MsgCtx.default (.wait 9)).1.block.timestamp = 9 := by decide
example : (step w0 {} Cambrian.MsgCtx.default (.wait 2)).1.block.timestamp = 3 := by decide
example : (step w0 {} Cambrian.MsgCtx.default (.wait 2)).1.block.number = 2 := by decide
-- The synthetic `#[with_time]` action rolls the block too.
example : (step w0 {} Cambrian.MsgCtx.default (.advanceTime 5)).1.block.number = 1 := by decide
-- Two `skip if`s: the body runs in source order, so each exit keeps the time
-- moved before it (first skip, second skip, no skip).
example : (step w0 {} Cambrian.MsgCtx.default (.pause 7)).1.block.timestamp = 2 := by decide
example : (step w0 {} Cambrian.MsgCtx.default (.pause 7)).1.block.number = 1 := by decide
example : (step w0 {} Cambrian.MsgCtx.default (.pause 3)).1.block.timestamp = 5 := by decide
example : (step w0 {} Cambrian.MsgCtx.default (.pause 3)).1.block.number = 2 := by decide
example : (step w0 {} Cambrian.MsgCtx.default (.pause 1)).1.block.timestamp = 12 := by decide
example : (step w0 {} Cambrian.MsgCtx.default (.pause 1)).1.block.number = 3 := by decide
end Clock.Spec.Invariants.single

namespace Clock.Spec.Invariants.multi
def w0 : World := World.withBox (World.withClock World.default {} Clock.State.default) {} Box.State.default
example : ((step w0 Cambrian.MsgCtx.default {} {} .c_touch).storage.clock {}).m_last = 17 := by decide
example : (step w0 Cambrian.MsgCtx.default {} {} (.c_pause 7)).block.timestamp = 2 := by decide
example : (step w0 Cambrian.MsgCtx.default {} {} (.c_pause 3)).block.timestamp = 5 := by decide
example : (step w0 Cambrian.MsgCtx.default {} {} (.c_pause 3)).block.number = 2 := by decide
example : (step w0 Cambrian.MsgCtx.default {} {} (.c_pause 1)).block.timestamp = 12 := by decide
end Clock.Spec.Invariants.multi
