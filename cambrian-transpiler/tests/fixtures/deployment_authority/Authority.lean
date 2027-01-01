-- Copyright (C) 2025-2026 The Cambrian Authors
-- SPDX-License-Identifier: GPL-3.0-only

import Cambrian.Generated.AuthorityStrangerRoutes

-- Conditional address separation is explicit: these are authorization lemmas,
-- not cryptographic collision-resistance theorems about CREATE2.
theorem foreign_creator_cannot_create_registry
    (w : Cambrian.Generated.World) (ctx : Cambrian.MsgCtx) (token : Cambrian.Address)
    (h : (AuthorityStranger.address {} == token) = false) :
    AuthorityStranger.Routes.occupyRegistry w {} ctx token =
      .error (Cambrian.ThrowCode.ofNat 710) := by
  simp [AuthorityStranger.Routes.occupyRegistry, h]
  rfl

theorem foreign_creator_cannot_create_holding
    (w : Cambrian.Generated.World) (ctx : Cambrian.MsgCtx)
    (token : Cambrian.Address) (order : Nat)
    (h : (AuthorityStranger.address {} == AuthorityRegistry.address { token := token }) = false) :
    AuthorityStranger.Routes.occupyHolding w {} ctx token order =
      .error (Cambrian.ThrowCode.ofNat 712) := by
  simp [AuthorityStranger.Routes.occupyHolding, h]
  rfl

def registryWorld (token : Cambrian.Address) : Cambrian.Generated.World :=
  Cambrian.Generated.World.withAuthorityRegistry Cambrian.Generated.World.default
    { token := token } { AuthorityRegistry.State.default with token := token }

theorem authorized_registry_creates_holding
    (ctx : Cambrian.MsgCtx) (token : Cambrian.Address) (order : Nat) :
    (match AuthorityRegistry.Routes.allocate (registryWorld token) { token := token }
       { ctx with sender := token } order with
     | .ok w => w.storage.authorityHolding_deployed { token := token, order := order }
     | .error _ => false) = true := by
  simp [AuthorityRegistry.Routes.allocate, AuthorityHolding.Routes.constructor, registryWorld,
    Cambrian.Generated.World.default, Cambrian.Generated.Storage.default,
    Cambrian.Generated.World.withAuthorityRegistry, Cambrian.Generated.World.withAuthorityHolding,
    Cambrian.WorldState.logCall]
  change decide (({ token := token, order := order } : AuthorityHolding.Identity) =
    { token := token, order := order }) = true
  simp

#print axioms foreign_creator_cannot_create_registry
#print axioms foreign_creator_cannot_create_holding
#print axioms authorized_registry_creates_holding
