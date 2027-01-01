// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

use crate::analysis::deployment_authority::{resolve, DeploymentPrincipal};
use crate::ast::{Entity, Program, Route};

/// The same identity-bound predicate at deployment admission and init entry.
pub(crate) fn guard(program: &Program, entity: &Entity, route: &Route,
    identity: &str, sender: &str, indent: usize) -> String
{
    let Some(authority) = resolve(program, entity, route).expect("validated constructor authority") else {
        return String::new();
    };
    let checks = authority.any_of.iter().map(|principal| {
        let address = match principal {
            DeploymentPrincipal::IdentityAddress(member) => format!("{identity}.{}", member.name),
            DeploymentPrincipal::EntityIdentity { entity, arguments } => {
                let fields = entity.members.iter().filter(|m| m.is_identity).zip(arguments)
                    .map(|(target, source)| format!("{} := {identity}.{}", target.name, source.name))
                    .collect::<Vec<_>>().join(", ");
                format!("{}.address ({{ {fields} }})", entity.name)
            }
        };
        format!("({sender} == {address})")
    }).collect::<Vec<_>>();
    format!("{}if !({}) then throw (Cambrian.ThrowCode.ofNat {})\n",
        "  ".repeat(indent), checks.join(" || "), authority.rejection_code)
}
