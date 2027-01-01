// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! `throw Name(args)` as an exact `Cambrian.ThrowCode.custom` term. Each
//! argument is encoded by its declared parameter type into a flat, injective
//! `List Cambrian.ErrorArg` (aggregates carry their field count, length,
//! variant index or option tag before their contents).

use crate::analysis::error_payload::{error_decl, payload_shape, PayloadShape};
use crate::ast::{Entity, Expr, Type};

use super::super::expr::{coerce_term_to_width, gen_expr, LeanExprCtx};
use super::types::{lean_field_ident, lower_type, lean_enum_ctor};

pub(crate) fn custom_error_term(name: &str, args: &[Expr], entity: &Entity, ctx: &LeanExprCtx<'_>) -> String {
    let program = ctx.type_ctx.program;
    let decl = error_decl(program, entity, name).expect("V38: declared custom error");
    assert_eq!(decl.params.len(), args.len(), "V39: custom error arity");
    let terms = decl
        .params
        .iter()
        .zip(args)
        .map(|(param, arg)| argument_term(arg, &param.ty, &param_shape(name, param, entity, program), ctx))
        .collect();
    custom_error_from_terms(name, terms, entity, program, ctx.type_ctx.use_nat_numerics)
}

fn param_shape(name: &str, param: &crate::ast::Param, entity: &Entity, program: &crate::ast::Program) -> PayloadShape {
    payload_shape(program, entity, &param.ty).unwrap_or_else(|why| {
        panic!("L18: error `{name}` parameter `{}` has {why}, which Lean cannot compare", param.name)
    })
}

/// `throw Name(args)` over argument terms already at the declared parameter
/// types.
pub(crate) fn custom_error_from_terms(
    name: &str,
    terms: Vec<String>,
    entity: &Entity,
    program: &crate::ast::Program,
    nat: bool,
) -> String {
    let decl = error_decl(program, entity, name).expect("V38: declared custom error");
    assert_eq!(decl.params.len(), terms.len(), "V39: custom error arity");
    let mut enc = Encoder { nat, fresh: 0 };
    let mut parts = Vec::new();
    let mut lets = String::new();
    for (param, mut term) in decl.params.iter().zip(terms) {
        let shape = param_shape(name, param, entity, program);
        if is_aggregate(&shape) {
            let x = enc.fresh();
            lets.push_str(&format!("let {x} := {term}; "));
            term = x;
        }
        enc.encode(&shape, &term, &mut parts);
    }
    format!("({lets}Cambrian.ThrowCode.custom {} {})", string_literal(name), render(parts))
}

/// Aggregates are read once per field / item; binding them first keeps the
/// argument expression from being repeated.
fn is_aggregate(shape: &PayloadShape) -> bool {
    matches!(shape, PayloadShape::Record { .. } | PayloadShape::List(_)
        | PayloadShape::Optional(_) | PayloadShape::Enumeration { .. })
}

/// The argument at its declared type: numeric literals and narrower operands
/// take the parameter's width, everything else is ascribed to the declared
/// type. The source expression is lowered on its own, then converted once.
fn argument_term(arg: &Expr, ty: &Type, shape: &PayloadShape, ctx: &LeanExprCtx<'_>) -> String {
    let mut c = ctx.dup();
    c.expected_bitvec_width = None;
    c.expected_signed = None;
    let term = gen_expr(arg, &c);
    let carrier = lower_type(ty, &ctx.type_ctx);
    match shape {
        PayloadShape::Unsigned(bits) | PayloadShape::Signed(bits) if !ctx.type_ctx.use_nat_numerics =>
            coerce_term_to_width(arg, &term, *bits, &c),
        _ => format!("({term} : {carrier})"),
    }
}

enum Part {
    Item(String),
    Run(String),
}

struct Encoder {
    nat: bool,
    fresh: usize,
}

impl Encoder {
    fn fresh(&mut self) -> String {
        self.fresh += 1;
        format!("__err{}", self.fresh)
    }

    /// `term` read as a `Nat`. Under `numerics: nat` the unsigned integer and
    /// `bytes32` carriers already are `Nat`; `usize` is `Nat` in every mode;
    /// `address`, `bytes4` and `pubkey` stay fixed-width in every mode.
    fn to_nat(&self, shape: &PayloadShape, term: &str) -> String {
        use PayloadShape::*;
        let is_nat = match shape {
            Natural => true,
            Unsigned(_) | FixedBytes(32) => self.nat,
            _ => false,
        };
        if is_nat { term.to_string() } else { format!("({term}).toNat") }
    }

    fn encode(&mut self, shape: &PayloadShape, term: &str, out: &mut Vec<Part>) {
        use PayloadShape::*;
        let item = |s: String| Part::Item(format!("Cambrian.ErrorArg.{s}"));
        match shape {
            Unsigned(bits) => out.push(item(format!("unsigned {bits} {}", self.to_nat(shape, term)))),
            Natural | Key => out.push(item(format!("unsigned 256 {}", self.to_nat(shape, term)))),
            Signed(bits) => {
                let value = if self.nat { term.to_string() } else { format!("({term}).toInt") };
                out.push(item(format!("signed {bits} {value}")));
            }
            FixedBytes(size) => out.push(item(format!("fixedBytes {size} {}", self.to_nat(shape, term)))),
            Address => out.push(item(format!("address {}", self.to_nat(shape, term)))),
            Boolean => out.push(item(format!("boolean {term}"))),
            Text => out.push(item(format!("text {term}"))),
            Bytes => out.push(item(format!("bytes {term}"))),
            Record { name, fields } => {
                out.push(item(format!("record {} {}", string_literal(name), fields.len())));
                for (field, shape) in fields {
                    self.encode(shape, &format!("({term}).{}", lean_field_ident(field)), out);
                }
            }
            List(inner) => {
                out.push(item(format!("list ({term}).length")));
                let x = self.fresh();
                let body = self.nested(inner, &x);
                out.push(Part::Run(format!("(({term}).flatMap (fun {x} => {body}))")));
            }
            Optional(inner) => {
                let x = self.fresh();
                let body = self.nested(inner, &x);
                out.push(Part::Run(format!(
                    "(({term}).elim [Cambrian.ErrorArg.optionNone] (fun {x} => Cambrian.ErrorArg.optionSome :: {body}))"
                )));
            }
            Enumeration { name, variants } => {
                let arms = variants.iter().enumerate().map(|(index, (variant, fields))| {
                    let binders = fields.iter().map(|_| self.fresh()).collect::<Vec<_>>();
                    let mut parts = vec![Part::Item(format!(
                        "Cambrian.ErrorArg.variant {} {index}", string_literal(name)))];
                    for (shape, x) in fields.iter().zip(&binders) {
                        self.encode(shape, x, &mut parts);
                    }
                    let pattern = std::iter::once(format!(".{}", lean_enum_ctor(variant)))
                        .chain(binders.iter().cloned()).collect::<Vec<_>>().join(" ");
                    format!(" | {pattern} => {}", render(parts))
                }).collect::<String>();
                out.push(Part::Run(format!("(match {term} with{arms})")));
            }
        }
    }

    fn nested(&mut self, shape: &PayloadShape, term: &str) -> String {
        let mut parts = Vec::new();
        self.encode(shape, term, &mut parts);
        render(parts)
    }
}

/// Adjacent single items share one list literal; aggregate runs are appended.
fn render(parts: Vec<Part>) -> String {
    let mut pieces = Vec::new();
    let mut items: Vec<String> = Vec::new();
    for part in parts {
        match part {
            Part::Item(s) => items.push(s),
            Part::Run(s) => {
                if !items.is_empty() {
                    pieces.push(format!("[{}]", items.join(", ")));
                    items.clear();
                }
                pieces.push(s);
            }
        }
    }
    if !items.is_empty() || pieces.is_empty() {
        pieces.push(format!("[{}]", items.join(", ")));
    }
    if pieces.len() == 1 { pieces.pop().unwrap() } else { format!("({})", pieces.join(" ++ ")) }
}

fn string_literal(s: &str) -> String {
    format!("\"{}\"", s.replace('\\', "\\\\").replace('"', "\\\""))
}
