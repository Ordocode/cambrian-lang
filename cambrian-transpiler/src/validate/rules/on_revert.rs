// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! E34: `<typed send> on revert throw …` (plan `typed-call-failure-remap`).
//!
//! The construct remaps the synchronous revert of a call, which only the EVM
//! domain has: on Acki Nacki and the container target a send is an
//! asynchronous message, so it is refused there. On the EVM domain it is
//! lowered by the checked printers only, so a route using it must be one the
//! checker owns; and the frozen predictable Lean profile does not lower it.
//! The checker itself refuses an untyped receiver, a private route and a
//! reply that is not a static scalar (also E34).

use crate::analysis::walk::for_each_action;
use crate::ast::{Entity, Route, RouteAction};
use crate::target::{Domain, Language};

use super::super::registry::ValidateCtx;
use super::super::Diagnostic;

fn uses_on_revert(route: &Route) -> bool {
    let mut found = false;
    for action in route.body.all_actions() {
        for_each_action(action, &mut |a| found |= matches!(a, RouteAction::OnRevert { .. }));
    }
    found
}

fn routes<'a>(ctx: &ValidateCtx<'a>) -> Vec<(&'a Entity, &'a Route)> {
    ctx.program
        .entities
        .iter()
        .flat_map(|e| e.routes.iter().map(move |r| (e, r)))
        .filter(|(_, r)| uses_on_revert(r))
        .collect()
}

pub(crate) fn run_e34(ctx: &ValidateCtx<'_>, diags: &mut Vec<Diagnostic>) {
    let Some(target) = ctx.target else { return };
    let using = routes(ctx);
    if using.is_empty() {
        return;
    }
    if target.domain() == Domain::Evm {
        // The checker's own refusals (an untyped receiver, a private route, a
        // reply that is not a static scalar) carry E34; the checker family
        // runner reports only its Y/X codes.
        let typed = crate::ir::checked::check_program(ctx.program, Domain::Evm);
        for e in typed.errors.into_iter().filter(|e| e.code == "E34") {
            let d = Diagnostic::error("E34", format!("`{}`: {}", e.owner, e.message));
            diags.push(match e.span {
                Some(span) => d.with_span(span),
                None => d,
            });
        }
    }
    for (entity, route) in using {
        let at = format!("entity '{}' route '{}'", entity.name, route.name);
        let mut refuse = |why: String| diags.push(Diagnostic::error("E34", format!("{at}: `on revert`: {why}")).with_span(route.span));
        if target.domain() != Domain::Evm {
            refuse(
                "a send on this target is an asynchronous message, with no synchronous revert to remap (EVM domain only)"
                    .into(),
            );
            continue;
        }
        if let Err(why) = crate::ir::checked::select_route(ctx.program, entity, route) {
            refuse(format!("the route must be one the checked printers own; it is not ({why})"));
        }
        if target.language() == Language::Lean && ctx.lean.predictable {
            refuse("not lowered by the predictable Lean profile (frozen)".into());
        }
    }
}
