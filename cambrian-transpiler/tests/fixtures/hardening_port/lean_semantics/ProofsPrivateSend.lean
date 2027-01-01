-- Copyright (C) 2025-2026 The Cambrian Authors
-- SPDX-License-Identifier: GPL-3.0-only

import Cambrian.Generated.PrivateProbeRoutes

-- A send of private `put` to this instance's own address. (EVM also reverts
-- `cam:self-only` for another instance; the Lean model does not check it.)

namespace PrivateInstanceObserver

def first : PrivateProbe.Identity := { key := 1 }
def second : PrivateProbe.Identity := { key := 2 }
def initial : Cambrian.Generated.World :=
  PrivateProbe.Routes.seed (PrivateProbe.Routes.seed
    (PrivateProbe.Routes.constructor (PrivateProbe.Routes.constructor
      Cambrian.Generated.World.default first Cambrian.MsgCtx.default)
      second Cambrian.MsgCtx.default) first Cambrian.MsgCtx.default 11)
    second Cambrian.MsgCtx.default 22

class ObservableWorld (α : Type) where
  result : α → Cambrian.RouteResult Cambrian.Generated.World
instance : ObservableWorld Cambrian.Generated.World where
  result world := .ok world
instance : ObservableWorld (Cambrian.RouteResult Cambrian.Generated.World) where
  result value := value

def valueOf {α : Type} [ObservableWorld α] (result : α) (identity : PrivateProbe.Identity) : Nat :=
  match ObservableWorld.result result with
  | .ok world => (world.storage.privateProbe identity).stored
  | .error _ => 0
def errorOf {α : Type} [ObservableWorld α] (result : α) : Option Cambrian.ThrowCode :=
  match ObservableWorld.result result with
  | .ok _ => none
  | .error reason => some reason

example : valueOf (PrivateProbe.Routes.sendTo initial first Cambrian.MsgCtx.default 1 91) first = 91 := by decide
example : valueOf (PrivateProbe.Routes.sendTo initial first Cambrian.MsgCtx.default 1 91) second = 22 := by decide
example : valueOf (PrivateProbe.Routes.checkedTarget initial first Cambrian.MsgCtx.default [1,2] 0 91) first = 91 := by decide
example : errorOf (PrivateProbe.Routes.checkedTarget initial first Cambrian.MsgCtx.default [] 0 91) = some (.panic 0x32) := by decide
example : valueOf (PrivateProbe.Routes.phasedSendTo initial first Cambrian.MsgCtx.default 1 91) first = 91 := by decide

end PrivateInstanceObserver
