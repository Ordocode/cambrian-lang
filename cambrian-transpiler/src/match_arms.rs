// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! Resolve bare-identifier match arms (`A => …`) before validation and codegen.
//!
//! Language rule: a bare identifier arm is an enum-variant pattern when it
//! names a variant of the scrutinee's enum, otherwise it is a catch-all
//! binder. The scrutinee's enum comes from a qualified sibling arm
//! (`Tag::B`) or from the declared type of a parameter, member, `^member`
//! or record field. Resolved arms become `MatchPattern::EnumVariant` (or
//! `EnumVariantWithData` with `_` payloads), so every backend and V47 / V66
//! see the same pattern; any `MatchPattern::Ident` left over is a binder.

use crate::ast::{
    map_expr, map_route_body, EnumDecl, Expr, ExprKind, Field, MatchArm, MatchPattern, Param, Pattern,
    Program, Record, Type, TypeAlias,
};
use std::collections::HashMap;

#[derive(Clone, Default)]
struct Scope {
    enums: HashMap<String, Vec<(String, usize)>>,
    records: HashMap<String, Vec<Field>>,
    aliases: HashMap<String, Type>,
    members: HashMap<String, Type>,
    locals: HashMap<String, Type>,
}

impl Scope {
    fn add_decls(&mut self, enums: &[EnumDecl], records: &[Record], aliases: &[TypeAlias]) {
        for e in enums {
            let variants = e
                .variants
                .iter()
                .map(|v| (v.name.clone(), v.fields.len()))
                .collect();
            self.enums.insert(e.name.clone(), variants);
        }
        for r in records {
            self.records.insert(r.name.clone(), r.fields.clone());
        }
        for a in aliases {
            self.aliases.insert(a.name.clone(), a.ty.clone());
        }
    }

    fn with_locals<'a>(&self, locals: impl IntoIterator<Item = (&'a str, &'a Type)>) -> Scope {
        let mut s = self.clone();
        s.locals = locals
            .into_iter()
            .map(|(n, t)| (n.to_string(), t.clone()))
            .collect();
        s
    }

    fn resolve(&self, ty: &Type) -> Type {
        let mut ty = ty.clone();
        for _ in 0..32 {
            match &ty {
                Type::Simple(n) if self.aliases.contains_key(n) => ty = self.aliases[n].clone(),
                _ => break,
            }
        }
        ty
    }

    fn expr_ty(&self, e: &Expr) -> Option<Type> {
        let ty = match &e.kind {
            ExprKind::Ident(n) => self.locals.get(n).or_else(|| self.members.get(n))?.clone(),
            ExprKind::TemporalRef(n) => self.members.get(n)?.clone(),
            ExprKind::FieldAccess(inner, field) => match self.resolve(&self.expr_ty(inner)?) {
                Type::Simple(rec) => self
                    .records
                    .get(&rec)?
                    .iter()
                    .find(|f| f.name == *field)?
                    .ty
                    .clone(),
                _ => return None,
            },
            _ => return None,
        };
        Some(self.resolve(&ty))
    }

    fn scrutinee_enum(&self, subject: &Expr, arms: &[MatchArm]) -> Option<String> {
        let from_arms = arms.iter().find_map(|a| match &a.pattern {
            MatchPattern::EnumVariant(en, _) | MatchPattern::EnumVariantWithData(en, _, _) => {
                Some(en.clone())
            }
            _ => None,
        });
        let name = match from_arms {
            Some(en) => en,
            None => match self.expr_ty(subject)? {
                Type::Simple(n) => n,
                _ => return None,
            },
        };
        self.enums.contains_key(&name).then_some(name)
    }

    fn rewrite(&self, expr: &mut Expr) {
        map_expr(expr, &mut |e| self.rewrite_node(e));
    }

    fn rewrite_node(&self, e: &mut Expr) {
        let ExprKind::Match(subject, arms) = &mut e.kind else { return };
        let Some(en) = self.scrutinee_enum(subject, arms) else { return };
        let variants = &self.enums[&en];
        for arm in arms.iter_mut() {
            let MatchPattern::Ident(name) = &arm.pattern else { continue };
            let Some((vn, arity)) = variants.iter().find(|(v, _)| v == name) else {
                continue;
            };
            arm.pattern = if *arity == 0 {
                MatchPattern::EnumVariant(en.clone(), vn.clone())
            } else {
                MatchPattern::EnumVariantWithData(
                    en.clone(),
                    vn.clone(),
                    vec![Pattern::Wildcard; *arity],
                )
            };
        }
    }
}

fn param_locals(params: &[Param]) -> impl Iterator<Item = (&str, &Type)> {
    params.iter().map(|p| (p.name.as_str(), &p.ty))
}

pub fn resolve_bare_variant_arms(program: &mut Program) {
    let mut global = Scope::default();
    global.add_decls(&program.enums, &program.records, &program.type_aliases);

    for fun in &mut program.pure_fns {
        global.with_locals(param_locals(&fun.params)).rewrite(&mut fun.body);
    }
    for lib in &mut program.libraries {
        for fun in &mut lib.pure_fns {
            global.with_locals(param_locals(&fun.params)).rewrite(&mut fun.body);
        }
    }

    for entity in &mut program.entities {
        let mut scope = global.clone();
        scope.add_decls(&entity.enums, &entity.records, &entity.type_aliases);
        scope.members = entity
            .members
            .iter()
            .map(|m| (m.name.clone(), m.ty.clone()))
            .collect();
        let route_params: HashMap<String, Vec<Param>> = entity
            .routes
            .iter()
            .map(|r| (r.name.clone(), r.params.clone()))
            .collect();

        for route in &mut entity.routes {
            let s = scope.with_locals(param_locals(&route.params));
            for fc in &mut route.from_clauses {
                for arg in &mut fc.args {
                    s.rewrite(arg);
                }
            }
            for wc in &mut route.where_clauses {
                s.rewrite(&mut wc.condition);
            }
            map_route_body(&mut route.body, &mut |e| s.rewrite_node(e));
        }
        for member in &mut entity.members {
            if let Some(default) = &mut member.default_value {
                scope.rewrite(default);
            }
            for tr in &mut member.transforms {
                let params = route_params.get(&tr.route_name).cloned().unwrap_or_default();
                let locals: Vec<(&str, &Type)> = tr
                    .params
                    .iter()
                    .zip(params.iter())
                    .filter_map(|(pat, p)| match pat {
                        Pattern::Ident(n) => Some((n.as_str(), &p.ty)),
                        _ => None,
                    })
                    .collect();
                scope.with_locals(locals).rewrite(&mut tr.body);
            }
        }
        for mac in &mut entity.macros {
            scope.with_locals(param_locals(&mac.params)).rewrite(&mut mac.body);
        }
    }
}
