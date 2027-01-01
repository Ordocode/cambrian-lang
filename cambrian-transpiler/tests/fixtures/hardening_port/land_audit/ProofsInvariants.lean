-- Copyright (C) 2025-2026 The Cambrian Authors
-- SPDX-License-Identifier: GPL-3.0-only

import Cambrian.Generated.LeftBoxSpec
import Cambrian.Generated.CapSpec
open Cambrian.Generated

namespace LeftBox.Spec.Invariants.skip_system
-- `skip if v > 0`: the step skips the write (the audit's counterexample).
example (w : World) (c : Cambrian.MsgCtx) : step w c {} {} (.a_put 1) = w := rfl
end LeftBox.Spec.Invariants.skip_system

namespace LeftBox.Spec.Invariants.assume_system
-- `assume v != 1` excludes the trace that refuted the statement.
example (w : World) (c : Cambrian.MsgCtx) : traceValid w c {} {} [.a_put 1] = false := rfl
example (w : World) (c : Cambrian.MsgCtx) : traceValid w c {} {} [.a_put 2, .b_ping] = true := rfl
end LeftBox.Spec.Invariants.assume_system

namespace Cap.Spec.Invariants.bounded
def w0 : World := World.withPot (World.withCap World.default {} Cap.State.default) {} Pot.State.default
-- The state-dependent bound reads the other instance: no cap, no write.
example : step w0 Cambrian.MsgCtx.default {} {} (.p_put 2) = w0 := rfl
-- Within the cap the write happens, except where `skip if` says not to.
example : ((step (step w0 Cambrian.MsgCtx.default {} {} (.c_raise 5)) Cambrian.MsgCtx.default {} {} (.p_put 2)).storage.pot {}).m_value = 2 := rfl
example : ((step (step w0 Cambrian.MsgCtx.default {} {} (.c_raise 5)) Cambrian.MsgCtx.default {} {} (.p_put 3)).storage.pot {}).m_value = 0 := rfl
example : traceValid w0 Cambrian.MsgCtx.default {} {} [.c_raise 6] = false := rfl
end Cap.Spec.Invariants.bounded
