-- Copyright (C) 2025-2026 The Cambrian Authors
-- SPDX-License-Identifier: GPL-3.0-only

import Cambrian.Generated.PayerRoutes
import Cambrian.Generated.PingRoutes
open Cambrian Cambrian.Generated

/-- A world where one `Sink` is live and the payer holds 1 wei. -/
def W : World :=
  { World.default with
    storage := { Storage.default with sink_live := [{}] }
    balances := fun _ => 1#256 }

/-- A raw value transfer to a live `Sink` runs its `receive`, whatever the host. -/
example (host : Host) (h : Payer.address {} ≠ Sink.address {}) :
    (Payer.Routes.pay host W {} MsgCtx.default (Sink.address {})).map
      (fun w => (w.storage.sink {}).m_hits) = .ok 1 := by
  simp (config := { decide := true })
    [Payer.Routes.pay, W, World.resolveSink, World.default, Storage.default, Sink.Routes.receive,
     Sink.Members.M_m_hits.receive, World.withSink, WorldState.call, WorldState.transfer,
     WorldState.logCall, Sink.State.default, h, bind, Except.bind, pure, Except.pure, Except.map]

/-- `Ping.ping` closes a cycle with `Pong.pong`: it stays on the host, which
    decides even when the receiver is a live `Pong`. -/
example (host : Host) (w : World) (ctx : MsgCtx)
    (hin : ∀ w ctx d, host.Pong_pong_inProgram w ctx d = .error (.ofNat 7))
    (hout : ∀ w ctx d, host.Pong_pong w ctx d = .error (.ofNat 7)) :
    Ping.Routes.ping host w {} ctx = .error (.ofNat 7) := by
  simp only [Ping.Routes.ping, bind, Except.bind, pure, Except.pure]
  split <;> (rename_i heq; split at heq <;> simp_all [Except.map])
