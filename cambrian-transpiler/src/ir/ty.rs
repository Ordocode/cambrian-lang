// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! Cambrian types for the IR layer.
//!
//! [`Ty`] is the checked type of the Checked IR: aliases are inlined, records and
//! enums keep the scope that declares them, and scalars are an enum. The older
//! string-based [`ResolvedType`] still serves the route IR until it migrates.

use std::collections::HashMap;
use std::fmt;

use crate::ast::Type;
use crate::target::Domain;

/// Builtin scalar types. Target width is a separate question: `usize` is a
/// distinct source type whose width each domain defines.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Scalar {
    Bool,
    UInt(u16),
    Int(u16),
    Usize,
    Address,
    Pubkey,
    String,
    Bytes,
    BytesN(u8),
}

impl Scalar {
    /// The scalar a source spelling names, if any.
    pub fn from_name(name: &str) -> Option<Self> {
        Some(match name {
            "u8" => Self::UInt(8),
            "u16" => Self::UInt(16),
            "u32" => Self::UInt(32),
            "u64" => Self::UInt(64),
            "u128" => Self::UInt(128),
            "U256" | "u256" | "uint256" => Self::UInt(256),
            "usize" => Self::Usize,
            "i8" => Self::Int(8),
            "i16" => Self::Int(16),
            "i32" => Self::Int(32),
            "i64" => Self::Int(64),
            "i128" => Self::Int(128),
            "i256" | "int256" | "I256" => Self::Int(256),
            "bool" => Self::Bool,
            "String" => Self::String,
            "bytes" | "CamData" => Self::Bytes,
            "address" => Self::Address,
            "pubkey" => Self::Pubkey,
            "bytes32" => Self::BytesN(32),
            "bytes4" => Self::BytesN(4),
            _ => return None,
        })
    }

    /// `(bits, signed)` of an integer scalar in `domain`.
    pub fn integer(self, domain: Domain) -> Option<(u16, bool)> {
        match self {
            Self::UInt(bits) => Some((bits, false)),
            Self::Int(bits) => Some((bits, true)),
            Self::Usize => Some((
                match domain {
                    Domain::Evm => 256,
                    Domain::Container | Domain::Tvm => 64,
                },
                false,
            )),
            _ => None,
        }
    }

    fn name(self) -> String {
        match self {
            Self::UInt(256) => "U256".into(),
            Self::UInt(bits) => format!("u{bits}"),
            Self::Int(bits) => format!("i{bits}"),
            Self::Usize => "usize".into(),
            Self::Bool => "bool".into(),
            Self::Address => "address".into(),
            Self::Pubkey => "pubkey".into(),
            Self::String => "String".into(),
            Self::Bytes => "bytes".into(),
            Self::BytesN(n) => format!("bytes{n}"),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum DeclarationScope {
    Program,
    Entity(String),
    Library(String),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum NominalKind {
    Record,
    Enum,
}

/// A record or enum, identified by the scope that declares it, so a same-named
/// declaration in another scope is a different type.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct NominalTypeId {
    pub scope: DeclarationScope,
    pub kind: NominalKind,
    pub name: String,
}

/// A checked Cambrian type.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Ty {
    Scalar(Scalar),
    TypedAddress(String),
    Nominal(NominalTypeId),
    Vec(Box<Ty>),
    Map(Box<Ty>, Box<Ty>),
    Option(Box<Ty>),
    Tuple(Vec<Ty>),
}

impl Ty {
    pub const BOOL: Ty = Ty::Scalar(Scalar::Bool);
    pub const U256: Ty = Ty::Scalar(Scalar::UInt(256));
    pub const STRING: Ty = Ty::Scalar(Scalar::String);

    pub fn uint(bits: u16) -> Ty {
        Ty::Scalar(Scalar::UInt(bits))
    }

    pub fn int(bits: u16) -> Ty {
        Ty::Scalar(Scalar::Int(bits))
    }

    /// `(bits, signed)` if this is an integer type in `domain`.
    pub fn integer(&self, domain: Domain) -> Option<(u16, bool)> {
        match self {
            Ty::Scalar(s) => s.integer(domain),
            _ => None,
        }
    }

    /// No part of the value lives in storage (no `HashMap` anywhere inside).
    /// Records and enums are checked by their declarations, not here.
    pub fn is_memory_value(&self) -> bool {
        match self {
            Ty::Map(..) => false,
            Ty::Vec(t) | Ty::Option(t) => t.is_memory_value(),
            Ty::Tuple(ts) => ts.iter().all(Ty::is_memory_value),
            Ty::Scalar(_) | Ty::TypedAddress(_) | Ty::Nominal(_) => true,
        }
    }
}

impl fmt::Display for Ty {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Ty::Scalar(s) => f.write_str(&s.name()),
            Ty::TypedAddress(e) => write!(f, "Address<{e}>"),
            Ty::Nominal(id) => f.write_str(&id.name),
            Ty::Vec(t) => write!(f, "Vec<{t}>"),
            Ty::Map(k, v) => write!(f, "HashMap<{k}, {v}>"),
            Ty::Option(t) => write!(f, "Option<{t}>"),
            Ty::Tuple(ts) => {
                f.write_str("(")?;
                for (i, t) in ts.iter().enumerate() {
                    if i > 0 {
                        f.write_str(", ")?;
                    }
                    write!(f, "{t}")?;
                }
                f.write_str(")")
            }
        }
    }
}

/// Normalized type used throughout the IR layer.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ResolvedType {
    Simple(String),
    Generic {
        name: String,
        params: Vec<ResolvedType>,
    },
    Tuple(Vec<ResolvedType>),
    TypedAddress(String),
}

impl ResolvedType {
    pub fn simple(name: impl Into<String>) -> Self {
        ResolvedType::Simple(name.into())
    }

    pub fn from_ast(ty: &Type, alias_map: &HashMap<String, Type>) -> Self {
        resolve_type(ty, alias_map)
    }

    /// Inline type aliases once, producing a [`ResolvedType`].
    pub fn resolve_aliases(ty: &Type, alias_map: &HashMap<String, Type>) -> Self {
        resolve_type(ty, alias_map)
    }

    pub fn to_ast(&self) -> Type {
        match self {
            ResolvedType::Simple(name) => Type::Simple(name.clone()),
            ResolvedType::Generic { name, params } => {
                Type::Generic(name.clone(), params.iter().map(ResolvedType::to_ast).collect())
            }
            ResolvedType::Tuple(elems) => {
                Type::Tuple(elems.iter().map(ResolvedType::to_ast).collect())
            }
            ResolvedType::TypedAddress(entity) => Type::TypedAddress(entity.clone()),
        }
    }
}

/// Single-pass alias inlining from `ast::Type` to [`ResolvedType`].
pub fn resolve_type(ty: &Type, alias_map: &HashMap<String, Type>) -> ResolvedType {
    match ty {
        Type::Simple(name) => alias_map
            .get(name)
            .map(|resolved| resolve_type(resolved, alias_map))
            .unwrap_or_else(|| ResolvedType::Simple(name.clone())),
        Type::Generic(name, params) => ResolvedType::Generic {
            name: name.clone(),
            params: params
                .iter()
                .map(|p| resolve_type(p, alias_map))
                .collect(),
        },
        Type::Tuple(elems) => ResolvedType::Tuple(
            elems
                .iter()
                .map(|e| resolve_type(e, alias_map))
                .collect(),
        ),
        Type::TypedAddress(entity) => ResolvedType::TypedAddress(entity.clone()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn scalar_spellings_and_domain_widths() {
        assert_eq!(Scalar::from_name("U256"), Some(Scalar::UInt(256)));
        assert_eq!(Scalar::from_name("u256"), Some(Scalar::UInt(256)));
        assert_eq!(Scalar::from_name("i64"), Some(Scalar::Int(64)));
        assert_eq!(Scalar::from_name("Amount"), None);
        assert_eq!(Scalar::Usize.integer(Domain::Evm), Some((256, false)));
        assert_eq!(Scalar::Usize.integer(Domain::Container), Some((64, false)));
        assert_eq!(Scalar::Bool.integer(Domain::Evm), None);
    }

    #[test]
    fn ty_displays_source_spelling_and_memory_shape() {
        let t = Ty::Option(Box::new(Ty::Tuple(vec![Ty::uint(64), Ty::Vec(Box::new(Ty::U256))])));
        assert_eq!(t.to_string(), "Option<(u64, Vec<U256>)>");
        assert!(t.is_memory_value());
        assert!(!Ty::Vec(Box::new(Ty::Map(Box::new(Ty::U256), Box::new(Ty::BOOL)))).is_memory_value());
    }

    #[test]
    fn resolve_type_inlines_aliases() {
        let aliases = HashMap::from([(
            "Counter".to_string(),
            Type::Simple("u64".to_string()),
        )]);
        let ty = resolve_type(&Type::Simple("Counter".to_string()), &aliases);
        assert_eq!(ty, ResolvedType::Simple("u64".to_string()));
    }

    #[test]
    fn resolve_type_chains_aliases() {
        let map = HashMap::from([
            ("A".to_string(), Type::Simple("B".to_string())),
            ("B".to_string(), Type::Simple("u32".to_string())),
        ]);
        assert_eq!(
            resolve_type(&Type::Simple("A".to_string()), &map),
            ResolvedType::Simple("u32".to_string())
        );
    }

    #[test]
    fn from_ast_matches_resolve_type() {
        let map = HashMap::from([("Amt".to_string(), Type::Simple("u64".to_string()))]);
        let ast = Type::Simple("Amt".to_string());
        assert_eq!(
            ResolvedType::from_ast(&ast, &map),
            resolve_type(&ast, &map)
        );
    }
}
