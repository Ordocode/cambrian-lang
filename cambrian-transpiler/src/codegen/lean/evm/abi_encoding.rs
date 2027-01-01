// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! Solidity ABI bytes for the hash intrinsics' inputs (default profile).
//!
//! `hashOf(..)` / `evm::keccak256(x)` hash `abi.encode(..)` on EVM and
//! `evm::keccak256Packed(..)` hashes `abi.encodePacked(..)`. The Lean model
//! keeps the hash opaque (`Cambrian.keccakBytes`) but feeds it the same bytes,
//! built with the prelude ABI encoders. An argument whose type is known but has
//! no exact serializer here makes the whole input a `Cambrian.abstractEncoding`
//! over the ordered source types and values. An argument whose source type the
//! Lean lowering cannot pin down (a `let` or pattern binder, most calls) yields
//! `None`, and the caller keeps the legacy per-arity opaque hash.

use crate::ast::{BinOp, Expr, ExprKind, Type, UnaryOp};
use crate::codegen::lean::core::types::lean_field_ident;
use crate::codegen::lean::expr::LeanExprCtx;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum EncodingMode {
    /// `abi.encode`
    Structured,
    /// `abi.encodePacked`
    Packed,
}

/// A source type as Solidity sees it at the encoding call.
#[derive(Clone)]
enum SourceTy {
    /// A declared type. `exact_width` is false when only the category is known
    /// (an arithmetic result), which suffices for one-word `abi.encode` slots.
    Declared { ty: Type, exact_width: bool },
    /// An integer literal: Solidity encodes it at its smallest fitting type.
    IntLiteral { negative: bool },
    StringLiteral,
    BytesLiteral,
}

enum Part {
    Static(String),
    Dynamic(String),
}

enum Encoded {
    Exact(Vec<Part>),
    /// Known types, no exact serializer: the ordered source types.
    Abstract(Vec<String>),
}

/// The `Cambrian.Bytes` term hashed by an intrinsic over `args`, or `None` when
/// an argument's source type is unknown to the Lean lowering.
pub(crate) fn hash_input_bytes(
    mode: EncodingMode,
    args: &[Expr],
    arg_terms: &[String],
    ctx: &LeanExprCtx<'_>,
) -> Option<String> {
    if args.is_empty() {
        return None;
    }
    let tys: Vec<SourceTy> = args
        .iter()
        .map(|a| source_type(a, ctx))
        .collect::<Option<_>>()?;
    if mode == EncodingMode::Packed
        && tys.iter().any(|t| matches!(t, SourceTy::Declared { exact_width: false, .. }))
    {
        return None;
    }
    match encode_all(mode, &tys, args, arg_terms, ctx)? {
        Encoded::Exact(parts) => Some(match mode {
            EncodingMode::Structured => tuple_term(&parts),
            EncodingMode::Packed => concat(
                parts
                    .into_iter()
                    .map(|p| match p {
                        Part::Static(t) | Part::Dynamic(t) => t,
                    })
                    .collect(),
            ),
        }),
        Encoded::Abstract(types) => {
            let values = if arg_terms.len() == 1 {
                format!("({})", arg_terms[0])
            } else {
                format!("({})", arg_terms.join(", "))
            };
            let mode = match mode {
                EncodingMode::Structured => ".structured",
                EncodingMode::Packed => ".packed",
            };
            Some(format!(
                "(Cambrian.abstractEncoding {} [{}] {})",
                mode,
                types.join(", "),
                values
            ))
        }
    }
}

fn encode_all(
    mode: EncodingMode,
    tys: &[SourceTy],
    args: &[Expr],
    arg_terms: &[String],
    ctx: &LeanExprCtx<'_>,
) -> Option<Encoded> {
    let mut parts = Vec::with_capacity(tys.len());
    let mut exact = true;
    for ((ty, arg), term) in tys.iter().zip(args).zip(arg_terms) {
        let part = match mode {
            EncodingMode::Structured => structured_arg(ty, arg, term, ctx),
            EncodingMode::Packed => packed_arg(ty, arg, term, ctx),
        };
        match part {
            Some(p) => parts.push(p),
            None => exact = false,
        }
    }
    if exact {
        return Some(Encoded::Exact(parts));
    }
    let types = tys
        .iter()
        .zip(args)
        .map(|(t, a)| encoding_source_type(t, a, ctx))
        .collect::<Option<_>>()?;
    Some(Encoded::Abstract(types))
}

fn structured_arg(ty: &SourceTy, arg: &Expr, term: &str, ctx: &LeanExprCtx<'_>) -> Option<Part> {
    match ty {
        SourceTy::Declared { ty, .. } => structured_part(ty, term, ctx, 0),
        SourceTy::IntLiteral { negative } => Some(Part::Static(literal_bytes(arg, 32, *negative)?)),
        SourceTy::StringLiteral => Some(Part::Dynamic(format!(
            "(Cambrian.abiEncodeBytes (Cambrian.abiPackedString {}))",
            term
        ))),
        SourceTy::BytesLiteral => Some(Part::Dynamic(format!("(Cambrian.abiEncodeBytes {})", term))),
    }
}

fn packed_arg(ty: &SourceTy, _arg: &Expr, term: &str, ctx: &LeanExprCtx<'_>) -> Option<Part> {
    let t = match ty {
        SourceTy::Declared { ty, .. } => packed_scalar(ty, term, ctx)?,
        SourceTy::IntLiteral { .. } => return None,
        SourceTy::StringLiteral => format!("(Cambrian.abiPackedString {})", term),
        SourceTy::BytesLiteral => format!("({})", term),
    };
    Some(Part::Static(t))
}

enum Scalar {
    Uint(u32),
    Int(u32),
    Bool,
    Address,
    String,
    Bytes,
}

fn scalar(ty: &Type) -> Option<Scalar> {
    if matches!(ty, Type::TypedAddress(_)) {
        return Some(Scalar::Address);
    }
    let Type::Simple(name) = ty else { return None };
    Some(match name.as_str() {
        "u8" => Scalar::Uint(8),
        "u16" => Scalar::Uint(16),
        "u32" => Scalar::Uint(32),
        "u64" => Scalar::Uint(64),
        "u128" => Scalar::Uint(128),
        "U256" | "uint256" | "bytes32" => Scalar::Uint(256),
        "i8" => Scalar::Int(8),
        "i16" => Scalar::Int(16),
        "i32" => Scalar::Int(32),
        "i64" => Scalar::Int(64),
        "i128" => Scalar::Int(128),
        "bool" => Scalar::Bool,
        "address" => Scalar::Address,
        "String" | "string" => Scalar::String,
        "bytes" => Scalar::Bytes,
        _ => return None,
    })
}

fn nat_of(term: &str, ctx: &LeanExprCtx<'_>) -> String {
    if ctx.type_ctx.use_nat_numerics {
        format!("({})", term)
    } else {
        format!("({}).toNat", term)
    }
}

fn int_of(term: &str, ctx: &LeanExprCtx<'_>) -> String {
    if ctx.type_ctx.use_nat_numerics {
        format!("({})", term)
    } else {
        format!("({}).toInt", term)
    }
}

fn scalar_bytes(s: &Scalar, width: u32, term: &str, ctx: &LeanExprCtx<'_>) -> String {
    match s {
        Scalar::Uint(_) => format!("(Cambrian.abiPackedNat {} {})", width, nat_of(term, ctx)),
        Scalar::Int(_) => format!("(Cambrian.abiPackedInt {} {})", width, int_of(term, ctx)),
        Scalar::Bool => format!("(Cambrian.abiPackedNat {} (if {} then 1 else 0))", width, term),
        Scalar::Address => format!("(Cambrian.abiPackedNat {} ({}).toNat)", width, term),
        Scalar::String => format!("(Cambrian.abiPackedString {})", term),
        Scalar::Bytes => format!("({})", term),
    }
}

fn packed_scalar(ty: &Type, term: &str, ctx: &LeanExprCtx<'_>) -> Option<String> {
    let s = scalar(&resolve(ty, ctx))?;
    let width = match s {
        Scalar::Uint(bits) | Scalar::Int(bits) => bits / 8,
        Scalar::Bool => 1,
        Scalar::Address => 20,
        Scalar::String | Scalar::Bytes => 0,
    };
    Some(scalar_bytes(&s, width, term, ctx))
}

const MAX_DEPTH: u32 = 8;

fn structured_part(ty: &Type, term: &str, ctx: &LeanExprCtx<'_>, depth: u32) -> Option<Part> {
    if depth > MAX_DEPTH {
        return None;
    }
    let ty = resolve(ty, ctx);
    if let Some(s) = scalar(&ty) {
        return Some(match s {
            Scalar::String => Part::Dynamic(format!(
                "(Cambrian.abiEncodeBytes (Cambrian.abiPackedString {}))",
                term
            )),
            Scalar::Bytes => Part::Dynamic(format!("(Cambrian.abiEncodeBytes {})", term)),
            _ => Part::Static(scalar_bytes(&s, 32, term, ctx)),
        });
    }
    match &ty {
        Type::Simple(name) => {
            let fields = record_fields(name, ctx)?;
            let mut parts = Vec::with_capacity(fields.len());
            for (field, fty) in fields {
                let fterm = format!("({}).{}", term, lean_field_ident(&field));
                parts.push(structured_part(&fty, &fterm, ctx, depth + 1)?);
            }
            if parts.iter().all(|p| matches!(p, Part::Static(_))) {
                Some(Part::Static(concat(
                    parts
                        .into_iter()
                        .map(|p| match p {
                            Part::Static(t) | Part::Dynamic(t) => t,
                        })
                        .collect(),
                )))
            } else {
                Some(Part::Dynamic(tuple_term(&parts)))
            }
        }
        Type::Generic(name, params) if name == "Vec" && params.len() == 1 => {
            let elem = format!("__abi_e{}", depth);
            let part = structured_part(&params[0], &elem, ctx, depth + 1)?;
            Some(Part::Dynamic(format!(
                "(Cambrian.abiPackedNat 32 ({}).length ++ Cambrian.abiEncodeTuple (({}).map fun {} => {}))",
                term,
                term,
                elem,
                part_ctor(&part)
            )))
        }
        _ => None,
    }
}

fn part_ctor(p: &Part) -> String {
    match p {
        Part::Static(t) => format!("Cambrian.AbiTuplePart.staticPart {}", t),
        Part::Dynamic(t) => format!("Cambrian.AbiTuplePart.dynamicPart {}", t),
    }
}

fn tuple_term(parts: &[Part]) -> String {
    format!(
        "(Cambrian.abiEncodeTuple [{}])",
        parts.iter().map(part_ctor).collect::<Vec<_>>().join(", ")
    )
}

fn concat(terms: Vec<String>) -> String {
    if terms.len() == 1 {
        return terms.into_iter().next().unwrap_or_default();
    }
    format!("({})", terms.join(" ++ "))
}

fn literal_bytes(arg: &Expr, width: u32, negative: bool) -> Option<String> {
    let lit = match &arg.kind {
        ExprKind::IntLiteral(v) => v,
        ExprKind::UnaryOp(UnaryOp::Neg, inner) => match &inner.kind {
            ExprKind::IntLiteral(v) => v,
            _ => return None,
        },
        _ => return None,
    };
    Some(if negative {
        format!("(Cambrian.abiPackedInt {} (-({} : Int)))", width, lit)
    } else {
        format!("(Cambrian.abiPackedNat {} {})", width, lit)
    })
}

fn resolve(ty: &Type, ctx: &LeanExprCtx<'_>) -> Type {
    let Type::Simple(name) = ty else { return ty.clone() };
    let alias = ctx
        .type_ctx
        .local_aliases
        .iter()
        .find(|a| &a.name == name)
        .or_else(|| ctx.type_ctx.program.type_aliases.iter().find(|a| &a.name == name));
    match alias {
        Some(a) => resolve(&a.ty, ctx),
        None => ty.clone(),
    }
}

/// Fields of record `name`, entity-local records shadowing program ones.
fn record_fields(name: &str, ctx: &LeanExprCtx<'_>) -> Option<Vec<(String, Type)>> {
    let rec = ctx
        .type_ctx
        .local_records
        .iter()
        .find(|r| r.name == name)
        .or_else(|| ctx.type_ctx.program.records.iter().find(|r| r.name == name))?;
    Some(rec.fields.iter().map(|f| (f.name.clone(), f.ty.clone())).collect())
}

fn source_type(expr: &Expr, ctx: &LeanExprCtx<'_>) -> Option<SourceTy> {
    let declared = |ty: Type| {
        Some(SourceTy::Declared {
            ty,
            exact_width: true,
        })
    };
    match &expr.kind {
        ExprKind::IntLiteral(_) => Some(SourceTy::IntLiteral { negative: false }),
        ExprKind::UnaryOp(UnaryOp::Neg, inner) if matches!(inner.kind, ExprKind::IntLiteral(_)) => {
            Some(SourceTy::IntLiteral { negative: true })
        }
        ExprKind::StringLiteral(_) => Some(SourceTy::StringLiteral),
        ExprKind::BytesLiteral(_) => Some(SourceTy::BytesLiteral),
        ExprKind::BoolLiteral(_) => declared(Type::Simple("bool".into())),
        ExprKind::Ident(name) => declared(ident_type(name, ctx)?),
        ExprKind::TemporalRef(name) => declared(member_type(name, ctx)?),
        ExprKind::Cast(_, ty) => declared(ty.clone()),
        ExprKind::MsgField(f) if f == "sender" => declared(Type::Simple("address".into())),
        ExprKind::FieldAccess(base, field) => {
            let SourceTy::Declared { ty, exact_width: true } = source_type(base, ctx)? else {
                return None;
            };
            let Type::Simple(rec) = resolve(&ty, ctx) else { return None };
            let fty = record_fields(&rec, ctx)?
                .into_iter()
                .find(|(n, _)| n == field)?
                .1;
            declared(fty)
        }
        ExprKind::FnCall(name, _) if name == "hashOf" => declared(Type::Simple("U256".into())),
        ExprKind::NamespacedCall { namespace, name, .. }
            if namespace == "evm" && matches!(name.as_str(), "keccak256" | "keccak256Packed") =>
        {
            declared(Type::Simple("U256".into()))
        }
        ExprKind::FnCall(name, _) => {
            if ctx.lets.contains(name) {
                return None;
            }
            let f = ctx.pure_fns.iter().find(|f| &f.name == name)?;
            declared(f.return_type.clone())
        }
        ExprKind::BinOp(lhs, op, rhs) => match op {
            BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::And | BinOp::Or => {
                declared(Type::Simple("bool".into()))
            }
            BinOp::Add
            | BinOp::Sub
            | BinOp::Mul
            | BinOp::Div
            | BinOp::Mod
            | BinOp::WrappingAdd
            | BinOp::WrappingSub
            | BinOp::WrappingMul => {
                let l = numeric_category(lhs, ctx);
                let r = numeric_category(rhs, ctx);
                let ty = match (l, r) {
                    (Some(Category::Literal), Some(Category::Literal)) => return None,
                    (Some(Category::Literal), Some(Category::Typed(t, s)))
                    | (Some(Category::Typed(t, s)), Some(Category::Literal)) => (t, s),
                    (Some(Category::Typed(a, sa)), Some(Category::Typed(_, sb))) if sa == sb => (a, sa),
                    _ => return None,
                };
                Some(SourceTy::Declared {
                    ty: ty.0,
                    exact_width: false,
                })
            }
            _ => None,
        },
        _ => None,
    }
}

enum Category {
    Literal,
    /// A typed integer operand and whether it is signed.
    Typed(Type, bool),
}

fn numeric_category(expr: &Expr, ctx: &LeanExprCtx<'_>) -> Option<Category> {
    match source_type(expr, ctx)? {
        SourceTy::IntLiteral { negative: false } => Some(Category::Literal),
        SourceTy::Declared { ty, .. } => match scalar(&resolve(&ty, ctx))? {
            Scalar::Uint(_) => Some(Category::Typed(ty, false)),
            Scalar::Int(_) => Some(Category::Typed(ty, true)),
            _ => None,
        },
        _ => None,
    }
}

fn member_type(name: &str, ctx: &LeanExprCtx<'_>) -> Option<Type> {
    ctx.entity
        .members
        .iter()
        .find(|m| m.name == name)
        .map(|m| m.ty.clone())
}

/// Declared type of a bare identifier, or `None` for a local binder (`let`,
/// pattern, loop element) whose type the Lean lowering does not track.
fn ident_type(name: &str, ctx: &LeanExprCtx<'_>) -> Option<Type> {
    if ctx.lets.contains(name) || ctx.nat_idents.contains(name) || ctx.hashmap_idents.contains(name) {
        return None;
    }
    if let Some(f) = ctx.pure_fn {
        return f
            .params
            .iter()
            .find(|p| p.name == name)
            .map(|p| p.ty.clone());
    }
    if let Some(route) = ctx
        .route_name
        .as_ref()
        .and_then(|r| ctx.entity.routes.iter().find(|rt| &rt.name == r))
    {
        if let Some(i) = ctx.route_arg_names.iter().position(|n| n == name) {
            return route.params.get(i).map(|p| p.ty.clone());
        }
        if let Some(p) = route.params.iter().find(|p| p.name == name) {
            return Some(p.ty.clone());
        }
        if ctx.route_params.contains(name) {
            return None;
        }
        return member_type(name, ctx);
    }
    None
}

fn encoding_source_type(ty: &SourceTy, arg: &Expr, ctx: &LeanExprCtx<'_>) -> Option<String> {
    match ty {
        SourceTy::Declared { ty, .. } => encoding_type_term(ty, ctx, 0),
        SourceTy::IntLiteral { negative } => {
            let lit = match &arg.kind {
                ExprKind::IntLiteral(v) => *v,
                ExprKind::UnaryOp(_, inner) => match &inner.kind {
                    ExprKind::IntLiteral(v) => *v,
                    _ => return None,
                },
                _ => return None,
            };
            let mut bits = 8u32;
            while bits < 256 && !literal_fits(&lit, bits, *negative) {
                bits += 8;
            }
            Some(format!("(.integer {} {})", bits, negative))
        }
        SourceTy::StringLiteral => Some(".string".into()),
        SourceTy::BytesLiteral => Some(".bytes".into()),
    }
}

fn literal_fits(v: &cambrian_core::U256, bits: u32, negative: bool) -> bool {
    let magnitude_bits = if v.hi != 0 {
        256 - v.hi.leading_zeros()
    } else {
        128 - v.lo.leading_zeros()
    };
    if negative {
        magnitude_bits < bits || (magnitude_bits == bits && v.lo.count_ones() + v.hi.count_ones() == 1)
    } else {
        magnitude_bits <= bits
    }
}

fn encoding_type_term(ty: &Type, ctx: &LeanExprCtx<'_>, depth: u32) -> Option<String> {
    if depth > MAX_DEPTH {
        return None;
    }
    let ty = resolve(ty, ctx);
    if let Some(s) = scalar(&ty) {
        let is_bytes32 = matches!(&ty, Type::Simple(n) if n == "bytes32");
        return Some(match s {
            Scalar::Uint(_) if is_bytes32 => "(.fixedBytes 32)".into(),
            Scalar::Uint(bits) => format!("(.integer {} false)", bits),
            Scalar::Int(bits) => format!("(.integer {} true)", bits),
            Scalar::Bool => ".boolean".into(),
            Scalar::Address => ".address".into(),
            Scalar::String => ".string".into(),
            Scalar::Bytes => ".bytes".into(),
        });
    }
    match &ty {
        Type::Simple(name) => {
            let local = |records: bool| {
                if records {
                    ctx.type_ctx.local_records.iter().any(|r| &r.name == name)
                } else {
                    ctx.type_ctx.local_enums.iter().any(|e| &e.name == name)
                }
            };
            let program_record = ctx.type_ctx.program.records.iter().any(|r| &r.name == name);
            let program_enum = ctx.type_ctx.program.enums.iter().any(|e| &e.name == name);
            let scope = |is_local: bool| {
                if is_local {
                    format!("(.entity \"{}\")", ctx.entity.name)
                } else {
                    ".program".to_string()
                }
            };
            if local(true) || program_record {
                Some(format!("(.record {} \"{}\")", scope(local(true)), name))
            } else if local(false) || program_enum {
                Some(format!("(.enumeration {} \"{}\")", scope(local(false)), name))
            } else {
                None
            }
        }
        Type::Generic(name, params) if matches!(name.as_str(), "Vec" | "Option" | "HashMap") => {
            let args = params
                .iter()
                .map(|p| encoding_type_term(p, ctx, depth + 1))
                .collect::<Option<Vec<_>>>()?;
            Some(format!("(.application \"{}\" [{}])", name, args.join(", ")))
        }
        Type::Tuple(elems) => {
            let args = elems
                .iter()
                .map(|p| encoding_type_term(p, ctx, depth + 1))
                .collect::<Option<Vec<_>>>()?;
            Some(format!("(.tuple [{}])", args.join(", ")))
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::literal_fits;
    use cambrian_core::U256;

    #[test]
    fn literal_types_are_the_smallest_fitting_integer() {
        let n = |v: u64| U256::from_u64(v);
        assert!(literal_fits(&n(255), 8, false));
        assert!(!literal_fits(&n(256), 8, false));
        assert!(literal_fits(&n(128), 8, true));
        assert!(!literal_fits(&n(129), 8, true));
        assert!(literal_fits(&n(127), 8, true));
        assert!(!literal_fits(&n(32768), 8, true));
        assert!(literal_fits(&n(32768), 16, true));
    }
}
