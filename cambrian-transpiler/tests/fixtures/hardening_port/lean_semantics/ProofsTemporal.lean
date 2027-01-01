-- Copyright (C) 2025-2026 The Cambrian Authors
-- SPDX-License-Identifier: GPL-3.0-only

import Cambrian.Generated.CaptureProbeRoutes

namespace TemporalForwarding
def inst : CaptureProbe.Identity := {}
def w : Cambrian.Generated.World :=
  Cambrian.Generated.World.withCaptureProbe Cambrian.Generated.World.default inst CaptureProbe.State.default
def after (r : Cambrian.RouteResult Cambrian.Generated.World) : List Nat :=
  match r with
  | .ok w' => let s := Cambrian.Generated.World.captureProbe w' inst; [s.m_source, s.m_dest, s.m_forward, s.m_last]
  | .error _ => []

-- `in step() => ^m_dest` reads the committed `m_dest`, not the entry value.
example : after (CaptureProbe.Routes.step w inst Cambrian.MsgCtx.default 3) = [7, 10, 10, 10] := by decide
example : after (CaptureProbe.Routes.mirror w inst Cambrian.MsgCtx.default 3) = [5, 8, 8, 0] := by decide
-- A local rebinding `bal` / `alias` does not change what `^m_dest` receives.
example : after (CaptureProbe.Routes.shadow w inst Cambrian.MsgCtx.default 3) = [7, 10, 10, 0] := by decide
end TemporalForwarding
