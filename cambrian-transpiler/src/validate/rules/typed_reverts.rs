// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! T41–T42: typed revert assertions (`expect throw Name(args)`, `expect panic <code>`).

use crate::ast::{Entity, ErrorDecl, ExpectThrowRef, Program, Span, TestStep};
use crate::ir::ty::{ResolvedType, Scalar};
use crate::target::Target;

use super::super::registry::ValidateCtx;
use super::super::Diagnostic;

fn is_typed(target: &ExpectThrowRef) -> bool {
    matches!(target, ExpectThrowRef::Custom { .. } | ExpectThrowRef::Panic(_))
}

fn spelling(target: &ExpectThrowRef) -> String {
    match target {
        ExpectThrowRef::Panic(_) => "expect panic".to_string(),
        other => format!("expect throw {other}"),
    }
}

/// Every test-like body with the entity it targets and the declaration's span.
fn bodies(program: &Program) -> Vec<(&str, Vec<&TestStep>, Span)> {
    let mut out = Vec::new();
    for t in &program.tests {
        out.push((t.entity_name.as_str(), t.body.iter().collect(), t.span));
    }
    for t in &program.fuzz_tests {
        out.push((t.entity_name.as_str(), t.body.iter().collect(), t.span));
    }
    for p in &program.properties {
        out.push((p.entity_name.as_str(), p.body.iter().collect(), p.span));
        for i in &p.instances {
            let body = if i.replace_catalog_body {
                i.body_delta.iter().collect()
            } else {
                p.body.iter().chain(&i.body_delta).collect()
            };
            out.push((p.entity_name.as_str(), body, i.span));
        }
    }
    out
}

fn lookup_error<'a>(program: &'a Program, entity: &'a Entity, name: &str) -> Option<&'a ErrorDecl> {
    entity.errors.iter().find(|e| e.name == name).or_else(|| program.errors.iter().find(|e| e.name == name))
}

fn t41(program: &Program, entity_name: &str, steps: &[&TestStep], span: Span, ds: &mut Vec<Diagnostic>) {
    let Some(subject) = program.entities.iter().find(|e| e.name == entity_name) else { return };
    let mut peers = std::collections::HashMap::new();
    let mut callee: Option<&Entity> = None;
    let (mut observed, mut typed) = (false, false);
    let mut push = |message: String| ds.push(Diagnostic::error("T41", message).with_span(span));
    for step in steps {
        match step {
            TestStep::DeployPeer { binding, entity, .. } => {
                callee = program.entities.iter().find(|e| e.name == *entity);
                if let Some(e) = callee {
                    peers.insert(binding.as_str(), e);
                }
                (observed, typed) = (false, false);
            }
            TestStep::Call { target, .. } => {
                callee = match target {
                    None => Some(subject),
                    Some(binding) => peers.get(binding.as_str()).copied(),
                };
                (observed, typed) = (false, false);
            }
            TestStep::ExpectThrow { target } => {
                if (is_typed(target) && observed) || (!is_typed(target) && typed) {
                    push(format!(
                        "`{}`: a call already has a revert assertion; each call takes at most one",
                        spelling(target)
                    ));
                }
                if let (ExpectThrowRef::Custom { name, args }, Some(entity)) = (target, callee) {
                    match lookup_error(program, entity, name) {
                        None => push(format!(
                            "`expect throw {name}(...)`: no error `{name}` is declared in entity '{}' or at program scope",
                            entity.name
                        )),
                        Some(decl) if decl.params.len() != args.len() => push(format!(
                            "`expect throw {name}(...)`: error `{name}` takes {} argument(s), {} given",
                            decl.params.len(),
                            args.len()
                        )),
                        Some(_) => {}
                    }
                }
                observed = true;
                typed |= is_typed(target);
            }
            _ => {}
        }
    }
}

pub fn run_t41(ctx: &ValidateCtx<'_>, ds: &mut Vec<Diagnostic>) {
    for (entity, steps, span) in bodies(ctx.program) {
        t41(ctx.program, entity, &steps, span, ds);
    }
}

/// Why Foundry cannot check this typed revert exactly, if it cannot. The
/// factory bubbles constructor and `initialize` revert data unchanged, so
/// deploys and init calls are checked like any other call.
fn foundry_refusal(program: &Program, callee: Option<&Entity>, target: &ExpectThrowRef) -> Option<String> {
    let Some(entity) = callee else {
        return Some("it does not follow a `call` or `deploy` step".to_string());
    };
    let ExpectThrowRef::Custom { name, .. } = target else { return None };
    let decl = lookup_error(program, entity, name)?;
    let aliases = crate::ir::lower::build_alias_map(program, entity);
    let unit_enum = |n: &str| {
        entity.enums.iter().chain(&program.enums).any(|e| e.name == n && e.variants.iter().all(|v| v.fields.is_empty()))
    };
    let param = decl.params.iter().find(|p| match crate::ir::ty::resolve_type(&p.ty, &aliases) {
        ResolvedType::Simple(n) => Scalar::from_name(&n).is_none() && !unit_enum(&n),
        ResolvedType::TypedAddress(_) => false,
        _ => true,
    })?;
    Some(format!(
        "parameter `{}` of error `{name}` is not a scalar, address or payload-free enum",
        param.name
    ))
}

/// Why the Lean target cannot check this typed revert exactly, if it cannot.
fn lean_refusal(
    ctx: &ValidateCtx<'_>,
    callee: Option<&Entity>,
    after_deploy: bool,
    target: &ExpectThrowRef,
) -> Option<String> {
    if ctx.lean.predictable {
        return Some("the predictable Lean profile compares numeric failure codes only".to_string());
    }
    if after_deploy {
        return Some(
            "it follows a `deploy` step, which Lean models by installing the peer's state without running its constructor"
                .to_string(),
        );
    }
    let Some(entity) = callee else {
        return Some("it does not follow a `call` or `deploy` step".to_string());
    };
    let ExpectThrowRef::Custom { name, .. } = target else { return None };
    let decl = lookup_error(ctx.program, entity, name)?;
    decl.params.iter().find_map(|p| {
        crate::analysis::error_payload::payload_shape(ctx.program, entity, &p.ty)
            .err()
            .map(|what| format!("parameter `{}` of error `{name}` has {what}, which Lean cannot compare", p.name))
    })
}

pub fn run_t42(ctx: &ValidateCtx<'_>, ds: &mut Vec<Diagnostic>) {
    for (entity_name, steps, span) in bodies(ctx.program) {
        let subject = ctx.program.entities.iter().find(|e| e.name == entity_name);
        let mut peers = std::collections::HashMap::new();
        let mut callee: Option<&Entity> = None;
        let mut after_deploy = false;
        for step in steps {
            match step {
                TestStep::DeployPeer { binding, entity, .. } => {
                    callee = ctx.program.entities.iter().find(|e| e.name == *entity);
                    if let Some(e) = callee {
                        peers.insert(binding.as_str(), e);
                    }
                    after_deploy = true;
                }
                TestStep::Call { target, .. } => {
                    callee = match target {
                        None => subject,
                        Some(binding) => peers.get(binding.as_str()).copied(),
                    };
                    after_deploy = false;
                }
                TestStep::ExpectThrow { target } if is_typed(target) => {
                    let reason = match ctx.target {
                        Some(Target::Evm) => foundry_refusal(ctx.program, callee, target),
                        Some(Target::Lean) => lean_refusal(ctx, callee, after_deploy, target),
                        _ => Some(format!(
                            "the `{}` target cannot check the exact revert payload",
                            ctx.target_name()
                        )),
                    };
                    if let Some(reason) = reason {
                        ds.push(
                            Diagnostic::error(
                                "T42",
                                format!("`{}` (a typed revert assertion) is not supported: {reason}", spelling(target)),
                            )
                            .with_span(span),
                        );
                    }
                }
                _ => {}
            }
        }
    }
}
