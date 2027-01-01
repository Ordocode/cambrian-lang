// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! Lean codegen — `TestDecl` → Lean theorem (P2.1).
//!
//! For each `TestDecl` whose `entity_name == E.name`, we emit a single
//! `theorem` under `<E>.Spec.Tests` whose body chains all `TestStep`s
//! into a `let s := …` sequence and conjoins all `expect …` clauses
//! into the goal (B-17: every expect is kept; see `lean_spec_steps`).
//! Proof bodies are always `by sorry` — P2 ships statements only.
//!
//! Wrapped calls (`route_fail_mode == true`) open a
//! `match … with | .error _ => … | .ok s => …` block; subsequent
//! steps land in the `.ok` arm. A trailing `expect throw <N>`
//! rewrites the `.error` arm of the latest wrapped call to
//! `n = <N>` and the `.ok` arm to `False`. Multiple wrapped calls
//! compose naturally via nesting.

use std::collections::{HashMap, HashSet};

use crate::ast::{Entity, Program, TestDecl, TestStep};

use super::super::core::emitter::line_comment;
use super::super::expr::LeanExprCtx;
use super::super::route::{route_fail_mode, route_is_view};
use super::spec::{slugify, SpecBlock, SpecDiag};
use super::spec_prefix::{self, CtxSetup};
use super::spec_steps::{
    alloc_peer_inst, call_event, dropped_step_comment, emit_body,
    collect_throw_targets, end_sent_values, guard_native_value, msg_ctx_event, lower_expect_effects, stale_result_comment, spec_state_var,
    collect_deploy_bindings, init_call_folded_into_deploy,
    note_sut_deploy_instance, sut_self_call_instance, SpecEvent, SpecStatementShape, SpecStepCtx,
};

// ---------------------------------------------------------------------------
// Public entry point
// ---------------------------------------------------------------------------

/// Emit the full `<E>.Spec.Tests` block for `entity` (or `None` when
/// no tests target it). Includes namespace open/close.
///
/// Under the predictable profile (B1), each theorem's type is lifted into an
/// `abbrev <slug>.statement : Prop` collected in `SpecBlock::statements`
/// (route-result `match`es rewritten to `RouteResult.{errCodeIs,okAnd}`
/// helper calls); `SpecBlock::proofs` carries `theorem <slug> :
/// <slug>.statement := by …`. The default profile emits the theorem inline
/// (byte-identical) with `statements == None`.
pub(crate) fn gen_tests_block(
    program: &Program,
    entity: &Entity,
    diags: &mut Vec<SpecDiag>,
    profile: super::super::LeanProfile,
) -> Option<SpecBlock> {
    let tests: Vec<&TestDecl> = program
        .tests
        .iter()
        .filter(|t| t.entity_name == entity.name)
        .collect();
    if tests.is_empty() {
        return None;
    }
    let predictable = profile.predictable;
    let ns = format!("{}.Spec.Tests", entity.name);
    let mut proofs = format!("namespace {}\n\n", ns);
    let mut stmts = if predictable {
        format!("namespace {}\n\n", ns)
    } else {
        String::new()
    };
    for t in tests {
        let th = gen_test_theorem(program, entity, t, profile, diags);
        if predictable {
            stmts.push_str(&format!(
                "abbrev {}.statement : Prop :=\n{}\n\n",
                th.slug, th.ty,
            ));
            proofs.push_str(&th.comments);
            proofs.push_str(&format!("theorem {} : {}.statement", th.slug, th.slug));
            proofs.push_str(&super::spec::emit_proof_tail(
                &th.proof_shape,
                entity,
                true,
                profile.proof_helpers,
                &th.slug,
                &[],
            ));
        } else {
            let pins: Vec<&crate::ast::Expr> = t.init_state.iter().map(|(_, v)| v).collect();
            proofs.push_str(&th.comments);
            proofs.push_str(&format!("theorem {} :\n{}", th.slug, th.ty));
            proofs.push_str(&super::spec::emit_proof_tail(
                &th.proof_shape,
                entity,
                false,
                profile.proof_helpers,
                &th.slug,
                &crate::analysis::pure_order::spec_pure_fns(program, entity, &pins, &t.body),
            ));
        }
        proofs.push('\n');
    }
    proofs.push_str(&format!("end {}\n\n", ns));
    if predictable {
        stmts.push_str(&format!("end {}\n\n", ns));
    }
    Some(SpecBlock {
        proofs,
        statements: if predictable { Some(stmts) } else { None },
    })
}

// ---------------------------------------------------------------------------
// Per-test theorem emission
// ---------------------------------------------------------------------------

struct TestTheorem {
    comments: String,
    slug: String,
    ty: String,
    proof_shape: SpecStatementShape,
}

fn gen_test_theorem(
    program: &Program,
    entity: &Entity,
    test: &TestDecl,
    profile: super::super::LeanProfile,
    diags: &mut Vec<SpecDiag>,
) -> TestTheorem {
    let mut comments = String::new();
    if let Some(tag) = &test.tag {
        line_comment(&mut comments, 0, &format!("tag: {}", tag));
    }
    if test.skip_from {
        line_comment(
            &mut comments,
            0,
            "WARNING: 'skip from' is not yet honoured by the Lean target — `from`-checks remain in place. (L7)",
        );
        diags.push(SpecDiag::warn(format!(
            "test '{}' for '{}': 'skip from' is not honoured on Lean (L7)",
            test.name, entity.name,
        )));
    }

    let slug = slugify(&test.name);
    let _hygiene = super::super::core::types::SpecHygiene::statement();
    let _frame = super::spec_frame::ActiveGuard::begin(format!("test \"{}\"", test.name));
    let _addresses = super::spec_addresses::StatementGuard::begin(
        !profile.predictable,
        super::spec_frame::active_address_literals(&entity.name),
    );

    let deploy_bindings = collect_deploy_bindings(&test.body);

    let mut events = lower_steps(program, entity, test, profile, diags);
    guard_native_value(program, entity, false, &mut events);
    end_sent_values(program, false, &mut events);
    if !profile.predictable {
        super::spec_steps::throws_first(&mut events);
    }

    let mut all_lets: HashSet<String> = HashSet::new();
    for ev in &events {
        if let SpecEvent::Let { name, .. } = ev {
            all_lets.insert(name.clone());
        }
    }

    let init_ctx = LeanExprCtx::for_spec(
        program,
        entity,
        spec_state_var(entity),
        HashSet::new(),
        HashSet::new(),
        profile,
    );
    let mut init_world_ctx = LeanExprCtx::for_spec(
        program,
        entity,
        spec_state_var(entity),
        HashSet::new(),
        HashSet::new(),
        profile,
    );
    init_world_ctx.instance_var = Some("inst".into());
    let world_ctx = LeanExprCtx::for_spec(
        program,
        entity,
        spec_state_var(entity),
        HashSet::new(),
        HashSet::new(),
        profile,
    )
    .with_world("w", "inst");
    let setup = CtxSetup {
        quant: Vec::new(),
        ctx_line: "let ctx : Cambrian.MsgCtx := Cambrian.MsgCtx.default\n".into(),
        block_line: None,
        balance_line: None,
    };
    let inst_line = spec_prefix::format_init_instance(entity, &test.init_state, &init_ctx);
    let inst_line = super::spec_addresses::with_subject_premises(entity, &test.body, inst_line, 1);
    let (pins, late_pins) = spec_prefix::split_let_keyed(&test.init_state, &test.body, profile.predictable);
    spec_prefix::pin_maps_after_lets(entity, &late_pins, &test.body, &world_ctx, &mut events);
    let c50 = spec_prefix::c50_world_lets(program, entity, &pins, &test.body, profile.predictable, &init_world_ctx, &world_ctx, "ctx")
        .unwrap_or_else(|| spec_prefix::C50Start {
            lines: spec_prefix::format_world_lets(entity, &pins, &init_world_ctx, &world_ctx),
            close: false,
        });
    let world_lets = c50.lines.clone();
    let mut ty = String::new();
    super::host::begin_statement();
    spec_prefix::emit_prefix_lets(&mut ty, 1, &setup, &inst_line, &world_lets);

    let throw_targets = collect_throw_targets(&events);
    let proof_shape = SpecStatementShape::from_events(&events, entity);
    let lower_ctx = SpecStepCtx {
        program,
        entity,
        params: HashSet::new(),
        lets: all_lets,
        deploy_bindings,
        profile,
    };

    emit_body(&events, 0, &throw_targets, 1, &lower_ctx, &mut ty);
    c50.finish(&mut ty);
    let ty = format!("{}{ty}", super::host::statement_binder("  "));
    TestTheorem {
        comments,
        slug,
        ty,
        proof_shape,
    }
}

// ---------------------------------------------------------------------------
// Event lowering
// ---------------------------------------------------------------------------

fn lower_steps(
    program: &Program,
    entity: &Entity,
    test: &TestDecl,
    profile: super::super::LeanProfile,
    diags: &mut Vec<SpecDiag>,
) -> Vec<SpecEvent> {
    let mut events = Vec::new();
    let mut sender_may_differ = false;
    let mut result_is_stale = false;
    let mut peer_bindings: HashMap<String, (String, String)> = HashMap::new();
    let mut deploy_init_applied: HashSet<String> = HashSet::new();
    let mut active_sut_inst: Option<String> = None;
    let mut subject_initialized = false;
    for (step_idx, step) in test.body.iter().enumerate() {
        match step {
            TestStep::Let { name, ty, value } => {
                events.push(SpecEvent::Let {
                    name: name.clone(),
                    ty: ty.clone(),
                    value: value.clone(),
                });
            }
            TestStep::SetContext { namespace, fields } => match namespace.as_str() {
                "msg" => {
                    sender_may_differ |= fields.iter().any(|(k, _)| k == "sender");
                    events.push(msg_ctx_event(&test.body, step_idx, fields))
                }
                "sys" => events.push(SpecEvent::SetSysCtx {
                    fields: fields.clone(),
                }),
                other => {
                    events.push(SpecEvent::Comment(format!(
                        "WARNING: unknown context namespace '{}' (T8) — skipped",
                        other,
                    )));
                    diags.push(SpecDiag::warn(format!(
                        "test '{}': unknown context namespace '{}' (T8)",
                        test.name, other,
                    )));
                }
            },
            TestStep::SetRegistry { entity_name, .. } => {
                events.push(SpecEvent::Comment(format!(
                    "TODO: SetRegistry for '{}' skipped on Lean target (TVM-only, mirrors E10)",
                    entity_name,
                )));
                diags.push(SpecDiag::warn(format!(
                    "test '{}': SetRegistry for '{}' skipped on Lean target",
                    test.name, entity_name,
                )));
            }
            TestStep::DeployPeer {
                binding,
                entity: peer,
                args,
                init_state,
            } => {
                let inst_var = alloc_peer_inst(binding);
                peer_bindings.insert(
                    binding.clone(),
                    (peer.clone(), inst_var.clone()),
                );
                let (applied, reverted) = super::spec_steps::push_deploy_events(
                    program,
                    &entity.name,
                    peer,
                    &inst_var,
                    args,
                    init_state,
                    &test.body[step_idx + 1..],
                    &mut events,
                );
                if applied {
                    deploy_init_applied.insert(binding.clone());
                }
                subject_initialized |= *peer == entity.name;
                if !reverted {
                    note_sut_deploy_instance(
                        &mut active_sut_inst,
                        &entity.name,
                        peer,
                        &inst_var,
                    );
                }
            }
            TestStep::Call {
                target: Some(binding),
                route,
                args,
            } => {
                let (peer_entity, inst_var) = match peer_bindings.get(binding) {
                    Some(p) => p.clone(),
                    None => {
                        events.push(dropped_step_comment(
                            &format!("call {}.{}", binding, route),
                            "undeclared deploy binding",
                        ));
                        result_is_stale = true;
                        continue;
                    }
                };
                let peer_ent = program
                    .entities
                    .iter()
                    .find(|e| e.name == peer_entity);
                if let Some(ent) = peer_ent {
                    if init_call_folded_into_deploy(
                        ent,
                        route,
                        binding,
                        &deploy_init_applied,
                    ) {
                        events.push(SpecEvent::Comment(format!(
                            "call {}.{} folded into deploy positional init",
                            binding, route
                        )));
                        result_is_stale = false;
                        continue;
                    }
                }
                let r = match peer_ent.and_then(|e| e.routes.iter().find(|r| r.name == *route)) {
                    Some(r) => r,
                    None => {
                        events.push(SpecEvent::Comment(format!(
                            "WARNING: call to unknown route '{}' on peer '{}' (T2)",
                            route, peer_entity,
                        )));
                        continue;
                    }
                };
                let fail = route_fail_mode(program, peer_ent.unwrap(), r);
                let view = route_is_view(r);
                events.push(call_event(route, args, view, Some(peer_entity), Some(inst_var), fail, false));
                result_is_stale = false;
            }
            TestStep::Call { target: None, route, args } => {
                let resolved = entity.routes.iter().find(|r| &r.name == route);
                let r = match resolved {
                    Some(r) => r,
                    None => {
                        events.push(SpecEvent::Comment(format!(
                            "WARNING: call to unknown route '{}' (T2)",
                            route,
                        )));
                        continue;
                    }
                };
                let fail = route_fail_mode(program, entity, r);
                let view = route_is_view(r);
                let self_inst = sut_self_call_instance(&active_sut_inst);
                let following = &&test.body[step_idx + 1..];
                let init = crate::ast::is_init_route(r);
                let guarded = profile.deterministic_addresses
                    && !profile.predictable
                    && sender_may_differ
                    && init
                    && crate::platform_throw::init_call_through_factory(subject_initialized, following);
                subject_initialized |= init && !crate::platform_throw::call_expects_throw(following);
                events.push(call_event(route, args, view, None, self_inst, fail, guarded));
                result_is_stale = false;
            }
            TestStep::ExpectState { fields } => {
                events.push(SpecEvent::ExpectState(fields.clone()));
            }
            TestStep::ExpectThrow { target } => {
                if result_is_stale {
                    events.push(stale_result_comment("expect throw"));
                } else {
                    events.push(SpecEvent::ExpectThrow { target: super::spec_steps::ThrowTarget::of(target) });
                }
            }
            TestStep::ExpectReturn { value } => {
                if result_is_stale {
                    events.push(stale_result_comment("expect return"));
                } else {
                    events.push(SpecEvent::ExpectReturn {
                        value: value.clone(),
                    });
                }
            }
            TestStep::ExpectReturnTuple { values } => {
                if result_is_stale {
                    events.push(stale_result_comment("expect return tuple"));
                } else {
                    events.push(SpecEvent::ExpectReturnTuple {
                        values: values.clone(),
                    });
                }
            }
            TestStep::ExpectReturnLens { path, value } => {
                if result_is_stale {
                    events.push(stale_result_comment("expect return lens"));
                } else {
                    events.push(SpecEvent::ExpectReturnLens {
                        path: path.clone(),
                        value: value.clone(),
                    });
                }
            }
            TestStep::ExpectPred { cond } => {
                let mentions_result =
                    crate::ast::expr_mentions_ident(cond, crate::ast::EXPECT_RESULT_NAME);
                if mentions_result && result_is_stale {
                    events.push(stale_result_comment("expect"));
                } else {
                    events.push(SpecEvent::ExpectPred { cond: cond.clone() });
                }
            }
            TestStep::ExpectEffects { elements } => {
                events.extend(lower_expect_effects(
                    elements,
                    diags,
                    &format!("test '{}'", test.name),
                    profile,
                ));
            }
            TestStep::ExpectEmit { event_name, args } => {
                events.push(SpecEvent::ExpectEmit {
                    event_name: event_name.clone(),
                    args: args.clone(),
                });
            }
            TestStep::Assume { .. }
            | TestStep::Bound { .. }
            | TestStep::SkipIf { .. }
            | TestStep::AdvanceTime { .. } => {
                events.push(SpecEvent::Comment(
                    "TODO: assume/bound/skipIf/advanceTime not allowed in test (T11/T12/T15/T16)"
                        .to_string(),
                ));
            }
        }
    }
    events
}
