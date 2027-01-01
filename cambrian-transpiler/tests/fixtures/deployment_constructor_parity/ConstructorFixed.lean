-- Copyright (C) 2025-2026 The Cambrian Authors
-- SPDX-License-Identifier: GPL-3.0-only

import Cambrian.Generated.DeploymentParentRoutes

def initialWorld : Cambrian.Generated.World :=
  Cambrian.Generated.World.withDeploymentParent Cambrian.Generated.World.default
    {} DeploymentParent.State.default

theorem nested_deploy_rejects_invalid_seed (ctx : Cambrian.MsgCtx) :
    (match DeploymentParent.Routes.spawn initialWorld {} ctx 0 with
     | .ok _ => false
     | .error e => e == Cambrian.ThrowCode.ofNat 702) = true := by
  simp [DeploymentParent.Routes.spawn,
    GuardedChild.Routes.constructor,
    initialWorld, Cambrian.Generated.World.default,
    Cambrian.Generated.Storage.default, Cambrian.Generated.World.withDeploymentParent,
    Cambrian.Generated.World.withGuardedChild, GuardedChild.State.default]
  rfl

theorem nested_deploy_executes_constructor_body (ctx : Cambrian.MsgCtx) :
    (match DeploymentParent.Routes.spawn initialWorld {} ctx 7 with
     | .ok w => w.storage.grandchild_deployed { key := 1 }
     | .error _ => false) = true := by
  simp [DeploymentParent.Routes.spawn,
    GuardedChild.Routes.constructor,
    Grandchild.Routes.constructor,
    initialWorld, Cambrian.Generated.World.default,
    Cambrian.Generated.Storage.default, Cambrian.Generated.World.withDeploymentParent,
    Cambrian.Generated.World.withGuardedChild, Cambrian.Generated.World.withGrandchild,
    GuardedChild.State.default]
  rfl

#print axioms nested_deploy_rejects_invalid_seed
#print axioms nested_deploy_executes_constructor_body

theorem constructor_arguments_use_caller_scope (ctx : Cambrian.MsgCtx) :
    (match DeploymentParent.Routes.shadow initialWorld {} ctx 42 with
     | .ok w => (w.storage.shadowChild {}).m_a == 10 && (w.storage.shadowChild {}).m_b == 42
     | .error _ => false) = true := by
  simp [DeploymentParent.Routes.shadow, ShadowChild.Routes.constructor,
    ShadowChild.Members.M_m_a.constructor,
    ShadowChild.Members.M_m_b.constructor, initialWorld,
    Cambrian.Generated.World.default, Cambrian.Generated.Storage.default,
    Cambrian.Generated.World.withDeploymentParent, Cambrian.Generated.World.withShadowChild,
    ShadowChild.State.default]
  rfl

#print axioms constructor_arguments_use_caller_scope
