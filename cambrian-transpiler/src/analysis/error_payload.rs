// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! Exact custom-error payload shapes for Lean (`Cambrian.ErrorArg`).
//! Validation (L18) and emission consume this same classification.

use super::walk::for_each_route_action;
use crate::ast::{EnumDecl, Entity, ErrorDecl, Program, Record, Route, RouteAction, RouteBody, Type};

/// One payload position, by its declared type. Widths are in bits for
/// integers and in bytes for fixed byte strings.
#[derive(Debug, Clone)]
pub enum PayloadShape {
    Unsigned(u32),
    /// `usize`: an unsigned word whose Lean carrier is `Nat` in every mode.
    Natural,
    /// `pubkey`: an unsigned 256-bit word that stays `BitVec` in every mode.
    Key,
    Signed(u32),
    FixedBytes(u32),
    Address,
    Boolean,
    Text,
    Bytes,
    Record { name: String, fields: Vec<(String, PayloadShape)> },
    List(Box<PayloadShape>),
    Optional(Box<PayloadShape>),
    Enumeration { name: String, variants: Vec<(String, Vec<PayloadShape>)> },
}

pub fn error_decl<'a>(program: &'a Program, entity: &'a Entity, name: &str) -> Option<&'a ErrorDecl> {
    entity.errors.iter().find(|e| e.name == name).or_else(|| program.errors.iter().find(|e| e.name == name))
}

/// Custom errors a route can raise: its `where` / `from` annotations, its
/// phases' `where` annotations and its `throw Name(…)` actions.
pub fn thrown_errors(route: &Route) -> Vec<String> {
    let mut names: Vec<String> = route.where_clauses.iter().filter_map(|w| w.error_name.clone())
        .chain(route.from_clauses.iter().filter_map(|c| c.error_name.clone()))
        .collect();
    if let RouteBody::Phased(phases) = &route.body {
        for phase in phases {
            names.extend(phase.where_clauses.iter().filter_map(|w| w.error_name.clone()));
        }
    }
    for_each_route_action(&route.body, |action| {
        if let RouteAction::ThrowCustom { name, .. } = action {
            names.push(name.clone());
        }
    });
    names
}

pub fn payload_shape(program: &Program, entity: &Entity, ty: &Type) -> Result<PayloadShape, String> {
    resolve(program, entity, ty, &mut Vec::new())
}

fn resolve(program: &Program, entity: &Entity, ty: &Type, open: &mut Vec<String>) -> Result<PayloadShape, String> {
    use PayloadShape::*;
    let name = match ty {
        Type::TypedAddress(_) => return Ok(Address),
        Type::Tuple(_) => return Err("a tuple".into()),
        Type::Generic(name, params) => {
            return match (name.as_str(), params.as_slice()) {
                ("Vec", [item]) => Ok(List(Box::new(resolve(program, entity, item, open)?))),
                ("Option", [item]) => Ok(Optional(Box::new(resolve(program, entity, item, open)?))),
                ("HashMap", _) => Err("a `HashMap`, which Lean models as a function".into()),
                _ => Err(format!("`{name}<…>`")),
            };
        }
        Type::Simple(name) => name,
    };
    let unsigned = |bits: &str| bits.parse::<u32>().ok();
    match name.as_str() {
        "bool" => return Ok(Boolean),
        "String" | "string" => return Ok(Text),
        "bytes" => return Ok(Bytes),
        "address" => return Ok(Address),
        "usize" => return Ok(Natural),
        "pubkey" => return Ok(Key),
        "U256" | "uint256" => return Ok(Unsigned(256)),
        "bytes4" => return Ok(FixedBytes(4)),
        "bytes32" => return Ok(FixedBytes(32)),
        n if n.starts_with('u') && unsigned(&n[1..]).is_some() => return Ok(Unsigned(unsigned(&n[1..]).unwrap())),
        n if n.starts_with('i') && unsigned(&n[1..]).is_some() => return Ok(Signed(unsigned(&n[1..]).unwrap())),
        _ => {}
    }
    if let Some(alias) = entity.type_aliases.iter().find(|a| a.name == *name)
        .or_else(|| program.type_aliases.iter().find(|a| a.name == *name))
    {
        return enter(name, open, |open| resolve(program, entity, &alias.ty, open));
    }
    if let Some(record) = find_record(program, entity, name) {
        return enter(name, open, |open| {
            let fields = record.fields.iter()
                .map(|f| Ok((f.name.clone(), resolve(program, entity, &f.ty, open)?)))
                .collect::<Result<_, String>>()?;
            Ok(Record { name: name.clone(), fields })
        });
    }
    if let Some(en) = find_enum(program, entity, name) {
        return enter(name, open, |open| {
            let variants = en.variants.iter()
                .map(|v| Ok((v.name.clone(), v.fields.iter()
                    .map(|f| resolve(program, entity, f, open)).collect::<Result<_, String>>()?)))
                .collect::<Result<_, String>>()?;
            Ok(Enumeration { name: name.clone(), variants })
        });
    }
    Err(format!("`{name}`"))
}

/// A type that contains itself would need a recursive encoder; it is refused
/// instead of being truncated.
fn enter(
    name: &str,
    open: &mut Vec<String>,
    f: impl FnOnce(&mut Vec<String>) -> Result<PayloadShape, String>,
) -> Result<PayloadShape, String> {
    if open.iter().any(|n| n == name) {
        return Err(format!("the recursive type `{name}`"));
    }
    open.push(name.to_string());
    let shape = f(open);
    open.pop();
    shape
}

fn find_record<'a>(program: &'a Program, entity: &'a Entity, name: &str) -> Option<&'a Record> {
    entity.records.iter().find(|r| r.name == name).or_else(|| program.records.iter().find(|r| r.name == name))
}

fn find_enum<'a>(program: &'a Program, entity: &'a Entity, name: &str) -> Option<&'a EnumDecl> {
    entity.enums.iter().find(|e| e.name == name).or_else(|| program.enums.iter().find(|e| e.name == name))
}
