// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! Constructor `from` authenticates the logical creator, not the factory.
//! Resolve only immutable identity inputs; no backend may guess a principal
//! from mutable state, constructor arguments or an unlowerable expression.

use crate::ast::{Entity, ExprKind, FromClauseKind, Member, Program, Route, Type};

pub enum DeploymentPrincipal<'a> {
    IdentityAddress(&'a Member),
    EntityIdentity { entity: &'a Entity, arguments: Vec<&'a Member> },
}

pub struct DeploymentAuthority<'a> {
    pub any_of: Vec<DeploymentPrincipal<'a>>,
    pub rejection_code: u32,
}

pub fn resolve<'a>(program: &'a Program, entity: &'a Entity, route: &Route)
    -> Result<Option<DeploymentAuthority<'a>>, String>
{
    if route.from_clauses.is_empty() { return Ok(None); }
    let identity = |name: &str| entity.members.iter()
        .find(|m| m.is_identity && m.name == name)
        .ok_or_else(|| format!("deployment authority must reference an identity member: '{name}'"));
    let mut any_of = Vec::new();
    let mut rejection_code = None;
    for clause in &route.from_clauses {
        if clause.with_params.is_some() || clause.error_name.is_some() || !clause.error_args.is_empty() {
            return Err("constructor authority supports identity bindings and numeric throws only".into());
        }
        let code = clause.error_code.ok_or("constructor authority requires an explicit numeric : throw")?;
        if rejection_code.is_some_and(|previous| previous != code) {
            return Err("constructor authority alternatives must share one rejection code".into());
        }
        rejection_code = Some(code);
        any_of.push(match clause.kind {
            FromClauseKind::Member => {
                let member = identity(&clause.entity_name)?;
                if member.ty != Type::Simple("address".into()) {
                    return Err("deployment authority member must have type address".into());
                }
                DeploymentPrincipal::IdentityAddress(member)
            }
            FromClauseKind::Entity => {
                let target = program.entities.iter().find(|e| e.name == clause.entity_name)
                    .ok_or("deployment authority must name an in-program entity")?;
                let ids: Vec<_> = target.members.iter().filter(|m| m.is_identity).collect();
                if ids.len() != clause.args.len() {
                    return Err("deployment authority entity identity arity mismatch".into());
                }
                let mut arguments = Vec::new();
                for (arg, target_id) in clause.args.iter().zip(ids) {
                    let ExprKind::Ident(name) = &arg.kind else {
                        return Err("deployment authority arguments must be identity member references".into());
                    };
                    let member = identity(name)?;
                    if member.ty != target_id.ty {
                        return Err(format!("deployment authority identity type mismatch: '{name}'"));
                    }
                    arguments.push(member);
                }
                DeploymentPrincipal::EntityIdentity { entity: target, arguments }
            }
        });
    }
    Ok(Some(DeploymentAuthority { any_of, rejection_code: rejection_code.unwrap() }))
}
