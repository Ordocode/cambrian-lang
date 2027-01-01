// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! Container-specific hard rejections for expressions without a native lowering.

use super::family_runners;
use super::tvm_constructs::collect_evm_compat;

#[allow(dead_code)]
pub const CODES: &[&str] = &["E24", "E25"];

family_runners! {
    "evm_compat", collect_evm_compat,
    run_e24 => "E24",
    run_e25 => "E25",
}

/// `X01` on the Container (Native) target: valid Cambrian the Rust host
/// cannot lower, refused before any output is written instead of emitted as
/// code that drops the form or does not compile.
///
/// - a `stateInit` send / `deploy` option: the container message carries only
///   `value` and `bounce`, so the option would be silently dropped;
/// - a library constant whose value calls a function or builds a collection:
///   a Rust `const` has no compile-time evaluation of calls, and a memory map
///   or `Vec` is a runtime value.
pub(crate) fn container_unlowerable(program: &crate::ast::Program, diags: &mut Vec<crate::validate::Diagnostic>) {
    use crate::ast::RouteAction;
    use crate::validate::Diagnostic;

    fn options_have_state_init(opts: Option<&crate::ast::Expr>) -> bool {
        use crate::ast::ExprKind;
        matches!(
            opts.map(|o| &o.kind),
            Some(ExprKind::RecordConstruct(_, fields) | ExprKind::RecordUpdate(_, fields))
                if fields.iter().any(|(k, _)| k == "stateInit")
        )
    }

    fn walk(actions: &[RouteAction], owner: &str, diags: &mut Vec<Diagnostic>) {
        for action in actions {
            match action {
                RouteAction::Send { send_options, .. }
                | RouteAction::Deploy { send_options, .. }
                | RouteAction::VarCall { send_options, .. } => {
                    if options_have_state_init(send_options.as_ref()) {
                        diags.push(Diagnostic::error(
                            "X01",
                            format!("{owner}: Container target does not implement TVM stateInit action options"),
                        ));
                    }
                }
                RouteAction::Conditional { then_actions, else_actions, .. } => {
                    walk(then_actions, owner, diags);
                    walk(else_actions, owner, diags);
                }
                RouteAction::For { body, .. } => walk(body, owner, diags),
                RouteAction::Rescue { action, .. } => walk(std::slice::from_ref(action.as_ref()), owner, diags),
                RouteAction::OnRevert { action, .. } => walk(std::slice::from_ref(action.as_ref()), owner, diags),
                _ => {}
            }
        }
    }

    fn runtime_value(e: &crate::ast::Expr) -> bool {
        use crate::ast::ExprKind;
        match &e.kind {
            ExprKind::FnCall(..)
            | ExprKind::MethodCall(..)
            | ExprKind::NamespacedCall { .. }
            | ExprKind::MacroRef(..)
            | ExprKind::EmptyCollection
            | ExprKind::ArrayLit(_) => true,
            ExprKind::BinOp(l, _, r) | ExprKind::Index(l, r) => runtime_value(l) || runtime_value(r),
            ExprKind::UnaryOp(_, i) | ExprKind::Cast(i, _) | ExprKind::FieldAccess(i, _) | ExprKind::Some(i) => {
                runtime_value(i)
            }
            ExprKind::Tuple(es) | ExprKind::Block(es) => es.iter().any(runtime_value),
            ExprKind::If(c, t, el) => runtime_value(c) || runtime_value(t) || el.as_deref().is_some_and(runtime_value),
            ExprKind::Let(_, v, b) => runtime_value(v) || runtime_value(b),
            ExprKind::RecordConstruct(_, fields) => fields.iter().any(|(_, v)| runtime_value(v)),
            _ => false,
        }
    }

    for entity in &program.entities {
        for route in &entity.routes {
            let owner = format!("`{}::{}`", entity.name, route.name);
            let actions: Vec<RouteAction> = route.body.all_actions().into_iter().cloned().collect();
            walk(&actions, &owner, diags);
        }
    }
    // Entity constants are literals already (V7).
    let constants = program
        .libraries
        .iter()
        .flat_map(|l| l.constants.iter().map(move |c| (l.name.as_str(), c)));
    for (scope, c) in constants {
        if runtime_value(&c.value) {
            diags.push(
                Diagnostic::error(
                    "X01",
                    format!(
                        "Native constant '{scope}.{}': a Rust constant cannot call a function or hold a runtime collection (memory map, `Vec`); use a `pure fn` instead",
                        c.name
                    ),
                )
                .with_span(c.span.clone()),
            );
        }
    }
}
