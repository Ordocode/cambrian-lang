-- Copyright (C) 2025-2026 The Cambrian Authors
-- SPDX-License-Identifier: GPL-3.0-only

import Cambrian.Generated.DeploymentParentRoutes
import Cambrian.Generated.GuardedChildRoutes

-- These are proofs of the defect in generated semantics, not product assurance.
-- No sorry, native_decide, additional axioms or edited generated definitions.

def initialWorld : Cambrian.Generated.World :=
  Cambrian.Generated.World.withDeploymentParent Cambrian.Generated.World.default
    {} DeploymentParent.State.default

theorem nested_deploy_accepts_rejected_seed (ctx : Cambrian.MsgCtx) :
    (match DeploymentParent.Routes.spawn initialWorld {} ctx 0 with
     | .ok _ => true
     | .error _ => false) = true := by
  rfl

theorem nested_deploy_omits_constructor_effect (ctx : Cambrian.MsgCtx) :
    (match DeploymentParent.Routes.spawn initialWorld {} ctx 7 with
     | .ok w => w.storage.grandchild_deployed { key := 1 }
     | .error _ => true) = false := by
  rfl

#print axioms nested_deploy_accepts_rejected_seed
#print axioms nested_deploy_omits_constructor_effect
