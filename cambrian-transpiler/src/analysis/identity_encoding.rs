// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! Supported lossless scalar identity encodings for Lean. Validation and
//! emission consume this same classification; unsupported types never become 0.

use crate::ast::{Entity, Program, Type};

#[derive(Debug)]
pub enum IdentityEncoding {
    Unsigned,
    Signed,
    Natural,
    Word,
    Boolean,
    Enumeration(Vec<String>),
}

pub fn identity_encoding(
    program: &Program,
    entity: &Entity,
    ty: &Type,
) -> Result<IdentityEncoding, String> {
    resolve(program, entity, ty, &mut Vec::new())
}

fn resolve(
    program: &Program,
    entity: &Entity,
    ty: &Type,
    aliases: &mut Vec<String>,
) -> Result<IdentityEncoding, String> {
    use IdentityEncoding::*;
    let Type::Simple(name) = ty else {
        return if matches!(ty, Type::TypedAddress(_)) {
            Ok(Word)
        } else {
            Err("structured identity types have no lossless Lean encoding".into())
        };
    };
    match name.as_str() {
        "bool" => return Ok(Boolean),
        "usize" => return Ok(Natural),
        "u8" | "u16" | "u32" | "u64" | "u128" | "U256" | "uint256" | "bytes32" => return Ok(Unsigned),
        "i8" | "i16" | "i32" | "i64" | "i128" => return Ok(Signed),
        "address" | "pubkey" | "bytes4" => return Ok(Word),
        _ => {}
    }
    // Match the type lowerer's alias precedence and detect cycles instead of
    // truncating recursion or inventing a value for an unresolved identity.
    if let Some(alias) = entity.type_aliases.iter().find(|a| a.name == *name)
        .or_else(|| program.type_aliases.iter().find(|a| a.name == *name))
    {
        if aliases.contains(name) {
            return Err(format!("cyclic identity alias '{name}'"));
        }
        aliases.push(name.clone());
        let result = resolve(program, entity, &alias.ty, aliases);
        aliases.pop();
        return result;
    }
    if entity.records.iter().any(|r| r.name == *name) {
        return Err(format!("identity record '{name}' has no lossless Lean encoding"));
    }
    if let Some(en) = entity.enums.iter().find(|e| e.name == *name)
        .or_else(|| program.enums.iter().find(|e| e.name == *name))
    {
        if en.variants.is_empty() || en.variants.iter().any(|v| !v.fields.is_empty()) {
            return Err(format!("identity enum '{name}' must have nonempty unit variants"));
        }
        return Ok(Enumeration(en.variants.iter().map(|v| v.name.clone()).collect()));
    }
    Err(format!("identity type '{name}' has no lossless Lean encoding"))
}
