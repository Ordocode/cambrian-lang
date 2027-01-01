// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! EVM codegen — Solidity type lowering, default values, let-binding stack.

use crate::ast::{Entity, Expr, ExprKind, Pattern, Program, Type};
use std::cell::RefCell as NamesCell;
use std::collections::HashSet as NameSet;

thread_local! {
    /// Names the source program declares at Solidity file scope, for the
    /// output being generated (see [`FileScopeNames`]).
    static FILE_SCOPE_NAMES: NamesCell<NameSet<String>> = NamesCell::new(NameSet::new());
}

/// Installs the file-scope source names of `program` for one Solidity output;
/// compiler helpers ([`helper_name`]) avoid them. Restores the previous set on
/// drop, so a nested generation sees its own program.
pub(crate) struct FileScopeNames(NameSet<String>);

impl FileScopeNames {
    pub(crate) fn install(program: &Program) -> Self {
        let names: NameSet<String> = program
            .pure_fns
            .iter()
            .map(|f| f.name.clone())
            .chain(program.entities.iter().map(|e| e.name.clone()))
            .chain(program.extern_entities.iter().map(|e| e.name.clone()))
            .chain(program.libraries.iter().map(|l| l.name.clone()))
            .chain(program.records.iter().map(|r| r.name.clone()))
            .chain(program.enums.iter().map(|e| e.name.clone()))
            .chain(program.events.iter().map(|e| e.name.clone()))
            .chain(program.errors.iter().map(|e| e.name.clone()))
            .collect();
        FileScopeNames(FILE_SCOPE_NAMES.with(|n| std::mem::replace(&mut *n.borrow_mut(), names)))
    }
}

impl Drop for FileScopeNames {
    fn drop(&mut self) {
        let previous = std::mem::take(&mut self.0);
        FILE_SCOPE_NAMES.with(|n| *n.borrow_mut() = previous);
    }
}

/// The Solidity name of the file-scope compiler helper `base` (`_toUint64`,
/// `_wadd`, `_cam_std_min`, ...): `base`, unless the source program declares
/// that name at file scope, in which case the helper moves to the `__cbr_`
/// namespace that N4 keeps out of source programs.
pub(crate) fn helper_name(base: &str) -> String {
    if FILE_SCOPE_NAMES.with(|n| n.borrow().contains(base)) {
        format!("__cbr_helper{base}")
    } else {
        base.to_string()
    }
}

/// `text`, a compiler-written helper definition block, with every helper it
/// declares or calls spelled by [`helper_name`]. Helper names start with `_`;
/// other identifiers in that text (`x`, `max` in `type(uint8).max`) are the
/// helper's own locals or Solidity's, never source names.
pub(crate) fn rename_helper_defs(text: &str) -> String {
    if FILE_SCOPE_NAMES.with(|n| n.borrow().is_empty()) {
        return text.to_string();
    }
    let mut out = String::with_capacity(text.len());
    let mut ident = String::new();
    let mut after_dot = false;
    let flush = |ident: &mut String, out: &mut String, after_dot: bool| {
        if !ident.is_empty() {
            if ident.starts_with('_') && !after_dot {
                out.push_str(&helper_name(ident));
            } else {
                out.push_str(ident);
            }
            ident.clear();
        }
    };
    let mut prev = ' ';
    for c in text.chars() {
        if c.is_ascii_alphanumeric() || c == '_' || c == '$' {
            if ident.is_empty() && c.is_ascii_digit() {
                out.push(c);
            } else {
                if ident.is_empty() {
                    after_dot = prev == '.';
                }
                ident.push(c);
            }
        } else {
            flush(&mut ident, &mut out, after_dot);
            out.push(c);
        }
        prev = c;
    }
    flush(&mut ident, &mut out, after_dot);
    out
}

use super::ctx::EvmCtx;
use super::iter::pattern_idents;
use super::option::option_struct_name;
use super::state::{is_payload_enum, payload_enum_zero_literal};

// ---------------------------------------------------------------------------
// Type helpers
// ---------------------------------------------------------------------------

pub(crate) fn is_entity_record(entity: &Entity, name: &str) -> bool {
    entity.records.iter().any(|r| r.name == name)
}

pub(crate) fn is_entity_enum(entity: &Entity, name: &str) -> bool {
    entity.enums.iter().any(|e| e.name == name)
}

pub(crate) fn is_mapping_type(ty: &Type) -> bool {
    matches!(ty, Type::Generic(name, _) if name == "HashMap")
}

/// Phase EVM-15 H4 (Cluster C): mangle Cambrian identifiers that
/// collide with Solidity reserved words / built-in type names. The
/// mangling is a single leading underscore — short enough to keep
/// generated code readable, distinctive enough to never clash with a
/// well-formed Cambrian identifier (Cambrian forbids leading
/// underscores in surface syntax).
///
/// Apply at:
///   1. parameter / return-binding declaration sites
///   2. local `let` binding sites
///   3. every identifier reference in expression lowering
///      (`ExprKind::Ident`, `ExprKind::TemporalRef`, etc.)
///
/// The function is idempotent: a sanitised name is itself a no-op on
/// the second pass (because the leading-underscore form isn't in the
/// reserved-words set).
pub(crate) fn sol_sanitize_ident(name: &str) -> String {
    (sol_reserved_word(name) || sol_global_name(name))
        .then(|| format!("_{}", name))
        .unwrap_or_else(|| name.to_string())
}

/// Pre-0.5 globals and builtins: legal identifiers that shadow a global, so
/// locals and parameters are renamed but struct fields keep them.
fn sol_global_name(name: &str) -> bool {
    matches!(
        name,
        "now" | "block" | "msg" | "tx" | "abi" | "keccak256"
        | "sha256" | "ripemd160" | "ecrecover" | "addmod" | "mulmod" | "selfdestruct"
        | "suicide" | "blockhash" | "gasleft" | "require" | "revert" | "assert"
    )
}

/// The target spelling of a record field: the source name, unless it is a
/// Solidity reserved word, which no Solidity identifier may be. Those take
/// the `__cbr_field_` prefix, which N4 keeps out of source programs, so the
/// mapping is injective without looking at the record's other fields.
pub(crate) fn sol_field_ident(name: &str) -> String {
    if sol_reserved_word(name) {
        format!("__cbr_field_{name}")
    } else {
        name.to_string()
    }
}

/// The Solidity parameter names of an `event` or `error` declaration, in
/// order. They are part of the contract's ABI, so only a name Solidity refuses
/// is escaped (`after` → `_after`); a global such as `msg` stays, since these
/// parameters have no body to shadow it in.
pub(crate) fn sol_abi_param_names<'a>(params: impl IntoIterator<Item = &'a str>) -> Vec<String> {
    let preferred = params
        .into_iter()
        .map(|p| if sol_reserved_word(p) { format!("_{p}") } else { p.to_string() });
    super::checked::distinct_names(&[], preferred)
}

/// Solidity keywords, built-in type names, and `this` / `super`: names no
/// Solidity declaration may have, not even a struct field or an event
/// parameter.
pub(crate) fn sol_reserved_word(name: &str) -> bool {
    let digits = |s: &str| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit());
    let sized_bytes = name
        .strip_prefix("bytes")
        .filter(|n| digits(n))
        .and_then(|n| n.parse::<u8>().ok())
        .is_some_and(|n| (1..=32).contains(&n));
    let fixed_point = name
        .strip_prefix("ufixed")
        .or_else(|| name.strip_prefix("fixed"))
        .and_then(|sizes| sizes.split_once('x'))
        .is_some_and(|(m, n)| digits(m) && digits(n));
    sized_bytes || fixed_point || matches!(
        name,
        // built-in type names
        "address" | "bool" | "bytes" | "string"
        | "int" | "int8" | "int16" | "int24" | "int32" | "int40" | "int48"
        | "int56" | "int64" | "int72" | "int80" | "int88" | "int96"
        | "int104" | "int112" | "int120" | "int128" | "int136" | "int144"
        | "int152" | "int160" | "int168" | "int176" | "int184" | "int192"
        | "int200" | "int208" | "int216" | "int224" | "int232" | "int240"
        | "int248" | "int256"
        | "uint" | "uint8" | "uint16" | "uint24" | "uint32" | "uint40" | "uint48"
        | "uint56" | "uint64" | "uint72" | "uint80" | "uint88" | "uint96"
        | "uint104" | "uint112" | "uint120" | "uint128" | "uint136" | "uint144"
        | "uint152" | "uint160" | "uint168" | "uint176" | "uint184" | "uint192"
        | "uint200" | "uint208" | "uint216" | "uint224" | "uint232" | "uint240"
        | "uint248" | "uint256"
        | "fixed" | "ufixed"
        // language keywords
        | "after" | "alias" | "apply" | "auto" | "byte" | "case" | "copyof"
        | "default" | "define" | "final" | "implements" | "in" | "inline"
        | "let" | "macro" | "match" | "mutable" | "null" | "of" | "partial"
        | "promise" | "reference" | "relocatable" | "sealed" | "sizeof"
        | "static" | "supports" | "switch" | "typedef" | "typeof" | "var"
        | "abstract" | "anonymous" | "as" | "assembly" | "break" | "calldata"
        | "catch" | "constant" | "constructor" | "continue" | "contract"
        | "delete" | "do" | "else" | "emit" | "enum" | "event" | "external"
        | "fallback" | "false" | "for" | "function" | "hex" | "if" | "immutable"
        | "import" | "indexed" | "interface" | "internal" | "is" | "library"
        | "mapping" | "memory" | "modifier" | "new" | "override" | "payable"
        | "pragma" | "private" | "public" | "pure" | "receive" | "return"
        | "returns" | "storage" | "struct" | "throw" | "true" | "try" | "type"
        | "unchecked" | "using" | "view" | "virtual" | "while"
        // declarable nowhere, though not keywords
        | "this" | "super"
    )
}

/// Phase EVM-15 H2 (Cluster A): return a Solidity literal that is
/// type-correct as the default value for `ty` when the Cambrian
/// source said `none` / `{}` / `[]`. `gen_expr` lowers all three to
/// the bare string `"0"`, which is fine for value types but fails
/// solc compilation for `string` / `bytes` / structs / arrays —
/// hence this thin lookup.
pub(crate) fn solidity_default_for_member_ty(entity: &Entity, ty: &Type, ctx: &EvmCtx) -> String {
    zero_value(entity, ty, ctx, Naming { own: "", inside: Some(entity) })
}

/// What a contract that hides a file-level name calls the file through (see
/// [`import_self`]).
pub(crate) const FILE_ALIAS: &str = "_cam_file.";

/// `code`, the text of `file_name`, importing itself when a contract in it
/// names a file-level type that one of the contract's own types hides.
/// Solidity has no other way to reach such a name.
pub(crate) fn import_self(code: String, file_name: &str) -> String {
    if !code.contains(FILE_ALIAS) {
        return code;
    }
    let alias = FILE_ALIAS.trim_end_matches('.');
    let at = code.find("pragma solidity").and_then(|p| code[p..].find('\n').map(|n| p + n + 1)).unwrap_or(0);
    format!("{}\nimport \"./{file_name}\" as {alias};\n{}", &code[..at], &code[at..])
}

/// How the printed code names a type.
#[derive(Clone, Copy)]
pub(crate) struct Naming<'a> {
    /// Before a type of the entity whose types are printed: `"Entity."` in a
    /// test contract, empty inside the entity's own contract.
    pub own: &'a str,
    /// The entity whose contract the code is printed in, if any: a program
    /// type it hides is named through [`FILE_ALIAS`].
    pub inside: Option<&'a Entity>,
}

impl Naming<'_> {
    /// The Solidity type `sol`, built from a type that `scope` declares.
    pub(crate) fn spell(&self, scope: &Entity, ctx: &EvmCtx, sol: String) -> String {
        if !std::ptr::eq(scope, ctx.program_types()) {
            qualify_own(scope, self.own, sol)
        } else if self.inside.is_some_and(|e| is_own_sol_type(e, &sol)) {
            format!("{FILE_ALIAS}{sol}")
        } else {
            sol
        }
    }
}

/// [`solidity_default_for_member_ty`] of a type that `scope` names, spelled as
/// `names` says. A program type's own fields are named in the program scope,
/// where a type of `scope` with the same name does not hide them.
pub(crate) fn zero_value(scope: &Entity, ty: &Type, ctx: &EvmCtx, names: Naming) -> String {
    match ty {
        Type::Simple(name) => match name.as_str() {
            "String" | "CamData" | "bytes" => "\"\"".to_string(),
            "address" => "address(0)".to_string(),
            "bool" => "false".to_string(),
            _ => {
                let scope = declaring_scope(scope, name, ctx);
                // A record: a struct literal with every field zero.
                if let Some(rec) = scope.records.iter().find(|r| r.name == *name) {
                    let zeros: Vec<String> = rec
                        .fields
                        .iter()
                        .map(|f| format!("{}: {}", sol_field_ident(&f.name), zero_value(scope, &f.ty, ctx, names)))
                        .collect();
                    return format!("{}({{{}}})", names.spell(scope, ctx, name.clone()), zeros.join(", "));
                }
                // Phase EVM-4 J1: payload enums lower to a tagged-union
                // struct; default = first variant with all payload
                // fields zero-initialised.
                let decl = scope.enums.iter().find(|e| e.name == *name).cloned();
                if let Some(decl) = decl.or_else(|| ctx.lookup_enum(name)) {
                    if is_payload_enum(&decl) {
                        return payload_enum_zero_literal(scope, &decl, ctx, names);
                    }
                    // A unit enum's zero is its first variant; a bare `0`
                    // does not convert to an enum.
                    return format!("{}(0)", names.spell(scope, ctx, name.clone()));
                }
                "0".to_string()
            }
        },
        Type::Generic(name, params) => match name.as_str() {
            "Vec" if !params.is_empty() => {
                let inner = sol_type_entity(scope, &params[0], false, ctx);
                format!("new {}[](0)", spell_built(scope, &params[0], ctx, names, inner))
            }
            "Option" if !params.is_empty() => {
                let name = spell_built(scope, &params[0], ctx, names, option_struct_name(&params[0]));
                let payload = zero_value(scope, &params[0], ctx, names);
                format!("{name}({{ tag: {name}_Tag.None, some_0: {payload} }})")
            }
            "Address" => "address(0)".to_string(),
            _ => "0".to_string(),
        },
        Type::TypedAddress(_) => "address(0)".to_string(),
        _ => "0".to_string(),
    }
}

/// [`Naming::spell`] for `sol`, an array or `Option` carrier of `ty` as
/// `scope` names it: it is declared where `ty`'s innermost type is.
fn spell_built(scope: &Entity, ty: &Type, ctx: &EvmCtx, names: Naming, sol: String) -> String {
    let mut root = ty;
    while let Type::Generic(_, params) = root {
        let [inner] = params.as_slice() else { break };
        root = inner;
    }
    let scope = match root {
        Type::Simple(name) => declaring_scope(scope, name, ctx),
        _ => scope,
    };
    names.spell(scope, ctx, sol)
}

/// The scope that declares the type `name` as `scope` sees it: `scope` itself,
/// or the program for a type only the program has.
pub(crate) fn declaring_scope<'a>(scope: &'a Entity, name: &str, ctx: &'a EvmCtx) -> &'a Entity {
    let has = |e: &Entity| is_entity_record(e, name) || is_entity_enum(e, name);
    let program = ctx.program_types();
    if !has(scope) && has(program) {
        program
    } else {
        scope
    }
}

/// A record with an array of structs (records or payload enums) in it, at any
/// depth of nested records. Without via-IR Solidity cannot copy such an array
/// from memory to storage, so the record is stored by [`store_in_pieces`].
pub(crate) fn is_stored_in_pieces(scope: &Entity, ty: &Type, ctx: &EvmCtx) -> bool {
    let Type::Simple(name) = ty else { return false };
    let scope = declaring_scope(scope, name, ctx);
    scope.records.iter().find(|r| &r.name == name).is_some_and(|rec| {
        rec.fields.iter().any(|f| is_struct_vec(scope, &f.ty, ctx) || is_stored_in_pieces(scope, &f.ty, ctx))
    })
}

fn is_struct_vec(scope: &Entity, ty: &Type, ctx: &EvmCtx) -> bool {
    let Type::Generic(vec, params) = ty else { return false };
    let [Type::Simple(name)] = params.as_slice() else { return false };
    let scope = declaring_scope(scope, name, ctx);
    vec == "Vec"
        && (is_entity_record(scope, name) || scope.enums.iter().any(|e| &e.name == name && is_payload_enum(e)))
}

/// Statements storing the memory value `value` of a record that
/// [`is_stored_in_pieces`] at `place`: field by field, an array of structs
/// cleared and refilled one element at a time. `index` names the loop variable.
pub(crate) fn store_in_pieces(place: &str, value: &str, scope: &Entity, ty: &Type, ctx: &EvmCtx, index: &str) -> String {
    if !is_stored_in_pieces(scope, ty, ctx) {
        return if is_struct_vec(scope, ty, ctx) {
            refill(place, value, index)
        } else {
            format!("{place} = {value};")
        };
    }
    let Type::Simple(name) = ty else { unreachable!("only a record is stored in pieces") };
    let scope = declaring_scope(scope, name, ctx);
    let rec = scope.records.iter().find(|r| &r.name == name).expect("a declared record");
    rec.fields
        .iter()
        .map(|f| {
            let field = sol_field_ident(&f.name);
            store_in_pieces(&format!("{place}.{field}"), &format!("{value}.{field}"), scope, &f.ty, ctx, index)
        })
        .collect::<Vec<_>>()
        .join(" ")
}

/// `place = value;` for an array of structs, one element at a time.
pub(crate) fn refill(place: &str, value: &str, index: &str) -> String {
    format!("delete {place}; for (uint256 {index} = 0; {index} < {value}.length; ++{index}) {{ {place}.push({value}[{index}]); }}")
}

/// The entity's own record or enum the Solidity type `t` (no data location) is
/// built from, if any: `t` is one, or an array or `Option` carrier of one
/// (`Cell[]`, `Option_Cell`, `Option_Cell_arr`). Its contract declares `t`.
pub(crate) fn is_own_sol_type(scope: &Entity, t: &str) -> bool {
    let mut root = t;
    loop {
        if is_entity_record(scope, root) || is_entity_enum(scope, root) {
            return true;
        }
        let Some(next) = root
            .strip_suffix("[]")
            .or_else(|| root.strip_prefix("Option_"))
            .or_else(|| root.strip_suffix("_arr"))
        else {
            return false;
        };
        root = next;
    }
}

/// `sol_ty` (a data location allowed) with `qualifier` when `scope` declares it.
pub(crate) fn qualify_own(scope: &Entity, qualifier: &str, sol_ty: String) -> String {
    if !qualifier.is_empty() && sol_ty.split_whitespace().next().is_some_and(|t| is_own_sol_type(scope, t)) {
        format!("{qualifier}{sol_ty}")
    } else {
        sol_ty
    }
}

/// EVM-3 Batch G2: does the expression evaluate to a HashMap value
/// (i.e. a Solidity `mapping(...)`)? Solidity disallows mappings as
/// local variables, so any `let x = <hashmap-typed>` binding has to
/// be inlined at codegen time. Recognises:
///
///   * a bare entity-member `Ident` of HashMap type,
///   * an `Index` into a HashMap entity member whose value type is
///     itself a HashMap (nested-mapping access),
///   * an `if cond { hashmap-typed } else { hashmap-typed }` whose
///     then-branch is HashMap-typed (the `else { {} }` branch is the
///     idiomatic boilerplate around `m.exists(k)`),
///   * `ExprKind::EmptyCollection` *only* when paired with a HashMap
///     context — we don't have type info here, so the caller is the
///     conditional check that already saw a HashMap then-branch.
fn is_nested_or_leaf_hashmap_value(ty: &Type) -> bool {
    matches!(ty, Type::Generic(g, _) if g == "HashMap") || is_mapping_type(ty)
}

pub(crate) fn is_hashmap_valued_expr(expr: &Expr, entity: &Entity) -> bool {
    match &expr.kind {
        ExprKind::Ident(name) => entity
            .members
            .iter()
            .find(|m| m.name == *name)
            .map_or(false, |m| is_mapping_type(&m.ty)),
        ExprKind::Index(base, _) => {
            if let ExprKind::Ident(name) = &base.as_ref().kind {
                if let Some(m) = entity.members.iter().find(|m| m.name == *name) {
                    if let Type::Generic(g, params) = &m.ty {
                        if g == "HashMap" && params.len() == 2 {
                            return is_nested_or_leaf_hashmap_value(&params[1]);
                        }
                    }
                }
            }
            false
        }
        ExprKind::If(_, then, _) => is_hashmap_valued_expr(then, entity),
        _ => false,
    }
}

/// Rewrite `expr` bottom-up, replacing any subexpression for which
/// `pick` returns `Some(replacement)`.
///
/// `pick` is consulted before descending, so a match short-circuits the
/// subtree — which is what a snapshot wants: once `m_balances[this]` has
/// been captured into a local, nothing inside it needs rewriting.
///
/// Binder-aware in the same way `subst_ident_in_expr` always was:
/// `let` / closure / `for` patterns that rebind a name stop
/// substitution inside their body. The check is by ident, so a `pick`
/// keyed on a compound expression is only shadowed when one of the
/// idents it mentions is rebound — conservative in the safe direction.
pub(crate) fn subst_expr_where(expr: &Expr, pick: &dyn Fn(&Expr) -> Option<Expr>) -> Expr {
    fn shadows(idents: &[String], pick: &dyn Fn(&Expr) -> Option<Expr>) -> bool {
        idents
            .iter()
            .any(|i| pick(&Expr::new(ExprKind::Ident(i.clone()))).is_some())
    }

    fn rec(e: &Expr, pick: &dyn Fn(&Expr) -> Option<Expr>) -> Expr {
        if let Some(replacement) = pick(e) {
            return replacement;
        }
        match &e.kind {
            ExprKind::TemporalRef(_)
            | ExprKind::IntLiteral(_)
            | ExprKind::BoolLiteral(_)
           
           
            | ExprKind::StringLiteral(_)
            | ExprKind::BytesLiteral(_)
            | ExprKind::None
            | ExprKind::EmptyCollection
            | ExprKind::MsgField(_)
            | ExprKind::SysField(_)
            | ExprKind::TraceField(_)
            | ExprKind::TraceCall { .. }
            | ExprKind::Ident(_)
            | ExprKind::EnumVariant(_, _) => e.clone(),
            ExprKind::BinOp(l, op, r2) => {
                Expr::new(ExprKind::BinOp(Box::new(rec(l, pick)), op.clone(), Box::new(rec(r2, pick))))
            }
            ExprKind::UnaryOp(op, x) => Expr::new(ExprKind::UnaryOp(op.clone(), Box::new(rec(x, pick)))),
            ExprKind::FieldAccess(b, f) => Expr::new(ExprKind::FieldAccess(Box::new(rec(b, pick)), f.clone())),
            ExprKind::Index(b, k) => Expr::new(ExprKind::Index(Box::new(rec(b, pick)), Box::new(rec(k, pick)))),
            ExprKind::FnCall(name, args) => Expr::new(ExprKind::FnCall(
                name.clone(),
                args.iter().map(|a| rec(a, pick)).collect(),
            )),
            ExprKind::MacroRef(name, args) => Expr::new(ExprKind::MacroRef(
                name.clone(),
                args.iter().map(|a| rec(a, pick)).collect(),
            )),
            ExprKind::MethodCall(b, m, args) => Expr::new(ExprKind::MethodCall(
                Box::new(rec(b, pick)),
                m.clone(),
                args.iter().map(|a| rec(a, pick)).collect(),
            )),
            ExprKind::If(c, t, el) => Expr::new(ExprKind::If(
                Box::new(rec(c, pick)),
                Box::new(rec(t, pick)),
                el.as_ref().map(|x| Box::new(rec(x, pick))),
            )),
            ExprKind::Let(p, v, b) => {
                // Inner `let n = ...` shadows the outer binding; stop
                // substituting inside its body in that case.
                let shadowed = shadows(&pattern_idents(p), pick);
                Expr::new(ExprKind::Let(
                    p.clone(),
                    Box::new(rec(v, pick)),
                    Box::new(if shadowed { (**b).clone() } else { rec(b, pick) }),
                ))
            }
            ExprKind::Block(items) => Expr::new(ExprKind::Block(items.iter().map(|i| rec(i, pick)).collect())),
            ExprKind::ArrayLit(items) => Expr::new(ExprKind::ArrayLit(items.iter().map(|i| rec(i, pick)).collect())),
            ExprKind::Cast(x, t) => Expr::new(ExprKind::Cast(Box::new(rec(x, pick)), t.clone())),
            ExprKind::Some(x) => Expr::new(ExprKind::Some(Box::new(rec(x, pick)))),
            ExprKind::Range(s, ee) => Expr::new(ExprKind::Range(Box::new(rec(s, pick)), Box::new(rec(ee, pick)))),
            ExprKind::Closure(params, body) => {
                let shadowed = params.iter().any(|p| shadows(&pattern_idents(p), pick));
                Expr::new(ExprKind::Closure(
                    params.clone(),
                    Box::new(if shadowed { (**body).clone() } else { rec(body, pick) }),
                ))
            }
            ExprKind::For(p, it, body) => {
                let shadowed = shadows(&pattern_idents(p), pick);
                Expr::new(ExprKind::For(
                    p.clone(),
                    Box::new(rec(it, pick)),
                    Box::new(if shadowed { (**body).clone() } else { rec(body, pick) }),
                ))
            }
            ExprKind::Tuple(items) => Expr::new(ExprKind::Tuple(items.iter().map(|i| rec(i, pick)).collect())),
            ExprKind::RecordConstruct(name, fields) => Expr::new(ExprKind::RecordConstruct(
                name.clone(),
                fields.iter().map(|(f, e)| (f.clone(), rec(e, pick))).collect(),
            )),
            ExprKind::RecordUpdate(b, fields) => Expr::new(ExprKind::RecordUpdate(
                Box::new(rec(b, pick)),
                fields.iter().map(|(f, e)| (f.clone(), rec(e, pick))).collect(),
            )),
            ExprKind::Match(s, arms) => Expr::new(ExprKind::Match(
                Box::new(rec(s, pick)),
                arms.iter()
                    .map(|a| crate::ast::MatchArm {
                        pattern: a.pattern.clone(),
                        body: rec(&a.body, pick),
                    })
                    .collect(),
            )),
            ExprKind::EnumVariantWithData(en, v, args) => Expr::new(ExprKind::EnumVariantWithData(
                en.clone(),
                v.clone(),
                args.iter().map(|a| rec(a, pick)).collect(),
            )),
            ExprKind::NamespacedCall {
                namespace,
                name,
                type_params,
                args,
            } => Expr::new(ExprKind::NamespacedCall {
                namespace: namespace.clone(),
                name: name.clone(),
                type_params: type_params.clone(),
                args: args.iter().map(|a| rec(a, pick)).collect(),
            }),
            ExprKind::AddressOf {
                entity_name,
                args,
                with_params,
            } => Expr::new(ExprKind::AddressOf {
                entity_name: entity_name.clone(),
                args: args.iter().map(|a| rec(a, pick)).collect(),
                with_params: with_params
                    .iter()
                    .map(|(f, e)| (f.clone(), rec(e, pick)))
                    .collect(),
            }),
            ExprKind::Encode { target_type, value } => Expr::new(ExprKind::Encode {
                target_type: target_type.clone(),
                value: Box::new(rec(value, pick)),
            }),
        }
    }
    rec(expr, pick)
}

fn pattern_binds_name(pat: &Pattern, name: &str) -> bool {
    match pat {
        Pattern::Ident(n) => n == name,
        Pattern::Wildcard | Pattern::None => false,
        Pattern::Tuple(items) => items.iter().any(|p| pattern_binds_name(p, name)),
        Pattern::Deref(inner) | Pattern::Some(inner) => pattern_binds_name(inner, name),
    }
}

fn is_hashmap_access_method(method: &str) -> bool {
    matches!(
        method,
        "exists" | "contains" | "keys" | "values" | "insert" | "update" | "remove" | "is_empty"
            | "iter" | "len"
    )
}

/// Like [`subst_ident_in_expr`], but when a closure parameter re-binds
/// `name` only *mapping-shaped* uses (`inner.exists`, `inner[k]`, …)
/// keep the HashMap substitution; bare `inner` in the closure body still
/// refers to the closure parameter (e.g. a `.fold` accumulator).
pub(crate) fn subst_hashmap_let_in_expr(expr: &Expr, name: &str, replacement: &Expr) -> Expr {
    fn rec(e: &Expr, n: &str, r: &Expr, closure_shadow: bool) -> Expr {
        match &e.kind {
            ExprKind::Ident(x) if x == n && !closure_shadow => r.clone(),
            ExprKind::TemporalRef(_)
            | ExprKind::IntLiteral(_)
            | ExprKind::BoolLiteral(_)
           
           
            | ExprKind::StringLiteral(_)
            | ExprKind::BytesLiteral(_)
            | ExprKind::None
            | ExprKind::EmptyCollection
            | ExprKind::MsgField(_)
            | ExprKind::SysField(_)
            | ExprKind::TraceField(_)
            | ExprKind::TraceCall { .. }
            | ExprKind::Ident(_)
            | ExprKind::EnumVariant(_, _) => e.clone(),
            ExprKind::BinOp(l, op, r2) => Expr::new(ExprKind::BinOp(
                Box::new(rec(l, n, r, closure_shadow)),
                op.clone(),
                Box::new(rec(r2, n, r, closure_shadow)),
            )),
            ExprKind::UnaryOp(op, x) => {
                Expr::new(ExprKind::UnaryOp(op.clone(), Box::new(rec(x, n, r, closure_shadow))))
            }
            ExprKind::FieldAccess(b, f) => {
                Expr::new(ExprKind::FieldAccess(Box::new(rec(b, n, r, closure_shadow)), f.clone()))
            }
            ExprKind::Index(b, k) => {
                let base = if closure_shadow {
                    if let ExprKind::Ident(x) = &b.as_ref().kind {
                        if x == n {
                            r.clone()
                        } else {
                            rec(b, n, r, closure_shadow)
                        }
                    } else {
                        rec(b, n, r, closure_shadow)
                    }
                } else {
                    rec(b, n, r, closure_shadow)
                };
                Expr::new(ExprKind::Index(
                    Box::new(base),
                    Box::new(rec(k, n, r, closure_shadow)),
                ))
            }
            ExprKind::FnCall(fname, args) => Expr::new(ExprKind::FnCall(
                fname.clone(),
                args.iter().map(|a| rec(a, n, r, closure_shadow)).collect(),
            )),
            ExprKind::MacroRef(fname, args) => Expr::new(ExprKind::MacroRef(
                fname.clone(),
                args.iter().map(|a| rec(a, n, r, closure_shadow)).collect(),
            )),
            ExprKind::MethodCall(b, method, args) => {
                let base = if closure_shadow && is_hashmap_access_method(method) {
                    if let ExprKind::Ident(x) = &b.as_ref().kind {
                        if x == n {
                            r.clone()
                        } else {
                            rec(b, n, r, closure_shadow)
                        }
                    } else {
                        rec(b, n, r, closure_shadow)
                    }
                } else {
                    rec(b, n, r, closure_shadow)
                };
                Expr::new(ExprKind::MethodCall(
                    Box::new(base),
                    method.clone(),
                    args.iter().map(|a| rec(a, n, r, closure_shadow)).collect(),
                ))
            }
            ExprKind::If(c, t, el) => Expr::new(ExprKind::If(
                Box::new(rec(c, n, r, closure_shadow)),
                Box::new(rec(t, n, r, closure_shadow)),
                el.as_ref()
                    .map(|x| Box::new(rec(x, n, r, closure_shadow))),
            )),
            ExprKind::Let(p, v, b) => {
                let shadowed = pattern_binds_name(p, n);
                Expr::new(ExprKind::Let(
                    p.clone(),
                    Box::new(rec(v, n, r, closure_shadow)),
                    Box::new(if shadowed {
                        (**b).clone()
                    } else {
                        rec(b, n, r, closure_shadow)
                    }),
                ))
            }
            ExprKind::Block(items) => Expr::new(ExprKind::Block(
                items.iter().map(|i| rec(i, n, r, closure_shadow)).collect(),
            )),
            ExprKind::ArrayLit(items) => Expr::new(ExprKind::ArrayLit(
                items.iter().map(|i| rec(i, n, r, closure_shadow)).collect(),
            )),
            ExprKind::Cast(x, t) => Expr::new(ExprKind::Cast(Box::new(rec(x, n, r, closure_shadow)), t.clone())),
            ExprKind::Some(x) => Expr::new(ExprKind::Some(Box::new(rec(x, n, r, closure_shadow)))),
            ExprKind::Range(s, ee) => Expr::new(ExprKind::Range(
                Box::new(rec(s, n, r, closure_shadow)),
                Box::new(rec(ee, n, r, closure_shadow)),
            )),
            ExprKind::Closure(params, body) => {
                let shadowed = params.iter().any(|p| pattern_binds_name(p, n));
                Expr::new(ExprKind::Closure(
                    params.clone(),
                    Box::new(rec(body, n, r, closure_shadow || shadowed)),
                ))
            }
            ExprKind::For(p, it, body) => {
                let shadowed = pattern_binds_name(p, n);
                Expr::new(ExprKind::For(
                    p.clone(),
                    Box::new(rec(it, n, r, closure_shadow)),
                    Box::new(if shadowed {
                        (**body).clone()
                    } else {
                        rec(body, n, r, closure_shadow)
                    }),
                ))
            }
            ExprKind::Tuple(items) => Expr::new(ExprKind::Tuple(
                items.iter().map(|i| rec(i, n, r, closure_shadow)).collect(),
            )),
            ExprKind::RecordConstruct(rname, fields) => Expr::new(ExprKind::RecordConstruct(
                rname.clone(),
                fields
                    .iter()
                    .map(|(f, e)| (f.clone(), rec(e, n, r, closure_shadow)))
                    .collect(),
            )),
            ExprKind::RecordUpdate(b, fields) => Expr::new(ExprKind::RecordUpdate(
                Box::new(rec(b, n, r, closure_shadow)),
                fields
                    .iter()
                    .map(|(f, e)| (f.clone(), rec(e, n, r, closure_shadow)))
                    .collect(),
            )),
            ExprKind::Match(s, arms) => Expr::new(ExprKind::Match(
                Box::new(rec(s, n, r, closure_shadow)),
                arms.iter()
                    .map(|a| crate::ast::MatchArm {
                        pattern: a.pattern.clone(),
                        body: rec(&a.body, n, r, closure_shadow),
                    })
                    .collect(),
            )),
            ExprKind::EnumVariantWithData(en, v, args) => Expr::new(ExprKind::EnumVariantWithData(
                en.clone(),
                v.clone(),
                args.iter().map(|a| rec(a, n, r, closure_shadow)).collect(),
            )),
            ExprKind::NamespacedCall {
                namespace,
                name: fname,
                type_params,
                args,
            } => Expr::new(ExprKind::NamespacedCall {
                namespace: namespace.clone(),
                name: fname.clone(),
                type_params: type_params.clone(),
                args: args.iter().map(|a| rec(a, n, r, closure_shadow)).collect(),
            }),
            ExprKind::AddressOf {
                entity_name,
                args,
                with_params,
            } => Expr::new(ExprKind::AddressOf {
                entity_name: entity_name.clone(),
                args: args.iter().map(|a| rec(a, n, r, closure_shadow)).collect(),
                with_params: with_params
                    .iter()
                    .map(|(f, e)| (f.clone(), rec(e, n, r, closure_shadow)))
                    .collect(),
            }),
            ExprKind::Encode { target_type, value } => Expr::new(ExprKind::Encode {
                target_type: target_type.clone(),
                value: Box::new(rec(value, n, r, closure_shadow)),
            }),
        }
    }
    rec(expr, name, replacement, false)
}

/// EVM-3 Batch G2: collapse the boilerplate `if m.exists(k) { m[k] }
/// else { {} }` shape that surrounds many Cambrian HashMap
/// let-bindings down to the underlying `m[k]`. Solidity mappings
/// already return a zero-default for missing keys, so the `else { {} }`
/// branch is a no-op on EVM. Returns `Some(simplified)` only when the
/// shape matches exactly; callers that don't match keep the original
/// expression and rely on the let-substitution path or other lowering
/// rules.
pub(crate) fn simplify_hashmap_let_alias_init(val: &Expr) -> Option<Expr> {
    if let ExprKind::If(cond, then, Some(els)) = &val.kind {
        if let ExprKind::MethodCall(base, method, args) = &cond.as_ref().kind {
            if method == "exists" && args.len() == 1 {
                if let (ExprKind::Ident(_), ExprKind::Index(_, _)) = (&base.as_ref().kind, &then.as_ref().kind) {
                    if matches!(&els.as_ref().kind, ExprKind::EmptyCollection) {
                        return Some((**then).clone());
                    }
                }
            }
        }
    }
    None
}

pub(crate) fn is_vec_type(ty: &Type) -> bool {
    matches!(ty, Type::Generic(name, params) if name == "Vec" && params.len() == 1)
}

/// Whether `array()` on a storage `Vec<T>` member needs an explicit write.
/// Composite elements (records / enums) cannot be copied from a `T[] memory`
/// temp into storage; an empty dynamic storage array is already correct.
pub(crate) fn vec_empty_transform_needs_write(
    entity: &Entity,
    ty: &Type,
    ctx: &EvmCtx,
) -> bool {
    let Type::Generic(name, params) = ty else {
        return true;
    };
    if name != "Vec" || params.is_empty() {
        return true;
    }
    match &params[0] {
        Type::Simple(inner) => {
            !(is_entity_record(entity, inner)
                || ctx.is_program_record(inner)
                || is_entity_enum(entity, inner)
                || ctx.is_program_enum(inner))
        }
        _ => true,
    }
}

/// Solidity type for an untyped integer literal (never implicit `address`).
pub(crate) fn infer_int_literal_sol_ty(v: &cambrian_core::U256) -> String {
    if !v.fits_u128() {
        "uint256".to_string()
    } else if v.lo > u128::from(u64::MAX) {
        "uint128".to_string()
    } else {
        "uint64".to_string()
    }
}

pub(crate) fn sol_type(ty: &Type, in_param: bool) -> String {
    match ty {
        Type::Simple(name) => match name.as_str() {
            // Phase EVM-P0-B (closes EVM_GAPS § 2.1.7): narrow integer
            // survival. Pre-P0-B every Cambrian narrow int (`u8` …
            // `u128`) widened to `uint256`, defeating Solidity's
            // storage-slot packing and forcing call sites to spend
            // 32 bytes on values that only need 1-16 bytes. Now we
            // map to the matching `uintN` directly. Solidity's
            // implicit literal conversion still lets call sites
            // write bare integer literals (e.g. `m_count + 1`)
            // without explicit casts. `usize` keeps its `uint256`
            // mapping (it's a pseudo-pointer / element-count type
            // and would mis-pack at narrow widths). `U256` keeps
            // `uint256` by name.
            "u8" => "uint8".to_string(),
            "u16" => "uint16".to_string(),
            "u32" => "uint32".to_string(),
            "u64" => "uint64".to_string(),
            "u128" => "uint128".to_string(),
            "usize" | "U256" => "uint256".to_string(),
            "i8" => "int8".to_string(),
            "i16" => "int16".to_string(),
            "i32" => "int32".to_string(),
            "i64" => "int64".to_string(),
            "i128" => "int128".to_string(),
            "i256" | "int256" | "I256" => "int256".to_string(),
            "bool" => "bool".to_string(),
            "String" => {
                if in_param {
                    "string memory".to_string()
                } else {
                    "string".to_string()
                }
            }
            "CamData" | "bytes" => {
                if in_param {
                    "bytes memory".to_string()
                } else {
                    "bytes".to_string()
                }
            }
            "address" => "address".to_string(),
            "pubkey" | "bytes32" => "bytes32".to_string(),
            "bytes4" => "bytes4".to_string(),
            _ => "uint256".to_string(),
        },
        Type::Generic(name, params) => {
            if name == "Vec" && params.len() == 1 {
                let base = sol_type(&params[0], false);
                if in_param {
                    format!("{}[] memory", base)
                } else {
                    format!("{}[]", base)
                }
            } else if name == "HashMap" && params.len() == 2 {
                format!(
                    "mapping({} => {})",
                    sol_type(&params[0], false),
                    sol_type(&params[1], false)
                )
            } else if name == "Option" && params.len() == 1 {
                let n = option_struct_name(&params[0]);
                if in_param {
                    format!("{} memory", n)
                } else {
                    n
                }
            } else {
                "bytes".to_string()
            }
        }
        Type::Tuple(_) => "bytes".to_string(),
        Type::TypedAddress(_) => "address".to_string(),
    }
}

pub(crate) fn sol_type_entity(entity: &Entity, ty: &Type, in_param: bool, ctx: &EvmCtx) -> String {
    match ty {
        Type::Simple(name) => {
            // Entity-local and program-scope records both lower to the
            // Solidity struct name (PM-002). Without the program-record
            // arm, `sol_type` erases unknown names to `uint256`.
            if is_entity_record(entity, name) || ctx.is_program_record(name) {
                if in_param {
                    format!("{} memory", name)
                } else {
                    name.clone()
                }
            } else if is_entity_enum(entity, name) || ctx.is_program_enum(name) {
                // Phase EVM-4 J1: payload enums lower to a Solidity
                // `struct`, which requires `memory` annotation in
                // parameter / local positions just like records.
                if in_param && ctx.is_payload_enum_named(name) {
                    format!("{} memory", name)
                } else {
                    name.clone()
                }
            } else {
                sol_type(ty, in_param)
            }
        }
        Type::Generic(name, params) if name == "Vec" && params.len() == 1 => {
            if let Type::Simple(inner) = &params[0] {
                if is_entity_record(entity, inner)
                    || ctx.is_program_record(inner)
                    || is_entity_enum(entity, inner)
                    || ctx.is_program_enum(inner)
                {
                    return if in_param {
                        format!("{}[] memory", inner)
                    } else {
                        format!("{}[]", inner)
                    };
                }
            }
            sol_type(ty, in_param)
        }
        // Entity-aware HashMap lowering: when the value (or key) type is an
        // entity-local record/enum, sol_type() would fall through to the
        // catch-all `_ => "uint256"` and lose the type information. Resolve
        // both halves through sol_type_entity so e.g. `HashMap<U256, Status>`
        // becomes `mapping(uint256 => Status)`.
        Type::Generic(name, params) if name == "HashMap" && params.len() == 2 => {
            let k = sol_type_entity(entity, &params[0], false, ctx);
            let v = sol_type_entity(entity, &params[1], false, ctx);
            format!("mapping({} => {})", k, v)
        }
        Type::Generic(name, params) if name == "Option" && params.len() == 1 => {
            let n = option_struct_name(&params[0]);
            if in_param {
                format!("{} memory", n)
            } else {
                n
            }
        }
        _ => sol_type(ty, in_param),
    }
}

/// Peel one `uint64(…)` wrapper so range-checked helpers see the wide expr.
fn strip_redundant_sol_narrow_cast<'a>(prim: &str, expr: &'a str) -> &'a str {
    let prefix = format!("{}(", prim);
    if expr.starts_with(&prefix) && expr.ends_with(')') {
        &expr[prefix.len()..expr.len() - 1]
    } else {
        expr
    }
}

pub(crate) fn wrap_checked_narrow_cast(target_sol_ty: &str, expr: &str) -> String {
    if expr.is_empty() {
        return expr.to_string();
    }
    let prim = match target_sol_ty {
        "uint8" | "uint16" | "uint32" | "uint64" | "uint128" | "int8" | "int16" | "int32"
        | "int64" | "int128" => target_sol_ty,
        _ => return format!("{}({})", target_sol_ty, expr),
    };
    if let Some(helper) = checked_downcast_helper_name(prim).map(helper_name) {
        if wrapper_covers_entire(expr, &format!("{}(", helper)) {
            return expr.to_string();
        }
        let wide = strip_redundant_sol_narrow_cast(prim, expr);
        return format!("{}({})", helper, wide);
    }
    format!("{}({})", prim, expr)
}

fn checked_downcast_helper_name(prim: &str) -> Option<&'static str> {
    match prim {
        "uint8" => Some("_toUint8"),
        "uint16" => Some("_toUint16"),
        "uint32" => Some("_toUint32"),
        "uint64" => Some("_toUint64"),
        "uint128" => Some("_toUint128"),
        "int8" => Some("_toInt8"),
        "int16" => Some("_toInt16"),
        "int32" => Some("_toInt32"),
        "int64" => Some("_toInt64"),
        "int128" => Some("_toInt128"),
        _ => None,
    }
}

/// Solidity 0.8 explicit downcasts wrap; Cambrian narrowing `as uN` panics
/// 0x11 if the value is out of range (PW3-O-007). File-scope so `pure fn`
/// bodies and contracts share the same helpers.
pub(crate) fn gen_checked_downcast_helpers() -> String {
    rename_helper_defs(concat!(
        "function _cam_overflow() pure { assembly (\"memory-safe\") { mstore(0, 0x4e487b71) mstore(0x20, 0x11) revert(0x1c, 0x24) } }\n",
        "function _toUint8(uint256 x) pure returns (uint8) { if (x > type(uint8).max) _cam_overflow(); return uint8(x); }\n",
        "function _toUint16(uint256 x) pure returns (uint16) { if (x > type(uint16).max) _cam_overflow(); return uint16(x); }\n",
        "function _toUint32(uint256 x) pure returns (uint32) { if (x > type(uint32).max) _cam_overflow(); return uint32(x); }\n",
        "function _toUint64(uint256 x) pure returns (uint64) { if (x > type(uint64).max) _cam_overflow(); return uint64(x); }\n",
        "function _toUint128(uint256 x) pure returns (uint128) { if (x > type(uint128).max) _cam_overflow(); return uint128(x); }\n",
        "function _toInt8(int256 x) pure returns (int8) { if (x < type(int8).min || x > type(int8).max) _cam_overflow(); return int8(x); }\n",
        "function _toInt16(int256 x) pure returns (int16) { if (x < type(int16).min || x > type(int16).max) _cam_overflow(); return int16(x); }\n",
        "function _toInt32(int256 x) pure returns (int32) { if (x < type(int32).min || x > type(int32).max) _cam_overflow(); return int32(x); }\n",
        "function _toInt64(int256 x) pure returns (int64) { if (x < type(int64).min || x > type(int64).max) _cam_overflow(); return int64(x); }\n",
        "function _toInt128(int256 x) pure returns (int128) { if (x < type(int128).min || x > type(int128).max) _cam_overflow(); return int128(x); }\n",
        "function _camI2U(int256 x) pure returns (uint256) { if (x < 0) _cam_overflow(); return uint256(x); }\n",
        "function _camU2I(uint256 x) pure returns (int256) { if (x > uint256(type(int256).max)) _cam_overflow(); return int256(x); }\n",
        "function _cam_sum_uint32(uint32[] memory xs) pure returns (uint32) { uint32 acc = 0; for (uint256 i = 0; i < xs.length; ++i) { acc += xs[i]; } return acc; }\n",
        "function _cam_sum_uint64(uint64[] memory xs) pure returns (uint64) { uint64 acc = 0; for (uint256 i = 0; i < xs.length; ++i) { acc += xs[i]; } return acc; }\n",
        "function _cam_sum_uint256(uint256[] memory xs) pure returns (uint256) { uint256 acc = 0; for (uint256 i = 0; i < xs.length; ++i) { acc += xs[i]; } return acc; }\n\n",
    ))
}

/// `prefix` includes the opening `(` (`uint64(` / `_toUint64(`). True only
/// when a matching close paren is the last character of `val`.
fn wrapper_covers_entire(val: &str, prefix: &str) -> bool {
    let Some(rest) = val.strip_prefix(prefix) else {
        return false;
    };
    let mut depth = 1i32;
    for (i, c) in rest.char_indices() {
        match c {
            '(' => depth += 1,
            ')' => {
                depth -= 1;
                if depth == 0 {
                    return i + c.len_utf8() == rest.len();
                }
            }
            _ => {}
        }
    }
    false
}

pub(crate) fn sol_return_type(entity: &Entity, ty: &Type, ctx: &EvmCtx) -> String {
    // Pass `in_param=true` so dynamic types (`Vec<T>`, `String`,
    // `bytes`, record memory) get the required `memory` data-location
    // annotation Solidity demands on returns. `in_param` is mis-named
    // historically — it really means "does this position need the
    // dynamic-type data location?", which is true for both function
    // parameters and return parameters.
    match ty {
        Type::Tuple(items) => items
            .iter()
            .map(|t| {
                if is_mapping_type(t) {
                    format!("{} storage", sol_type_entity(entity, t, false, ctx))
                } else {
                    sol_type_entity(entity, t, true, ctx)
                }
            })
            .collect::<Vec<_>>()
            .join(", "),
        _ if is_mapping_type(ty) => {
            format!("{} storage", sol_type_entity(entity, ty, false, ctx))
        }
        _ => sol_type_entity(entity, ty, true, ctx),
    }
}

pub(crate) fn default_value(ty: &Type) -> String {
    match ty {
        Type::Simple(name) => match name.as_str() {
            "bool" => "false".to_string(),
            "String" => "\"\"".to_string(),
            "bytes" => "\"\"".to_string(),
            "address" => "address(0)".to_string(),
            "pubkey" => "bytes32(0)".to_string(),
            _ => "0".to_string(),
        },
        Type::TypedAddress(_) => "address(0)".to_string(),
        Type::Generic(name, _) if name == "HashMap" => String::new(),
        // G-U3: dynamic Solidity arrays default-initialise to empty
        // at storage allocation; an explicit `m_xyz = 0;` would fail
        // to type-check, so we elide the default-write entirely.
        Type::Generic(name, _) if name == "Vec" => String::new(),
        _ => "0".to_string(),
    }
}

/// A `Vec` / `HashMap` anywhere in `ty`: the positions a public Solidity
/// getter cannot return as a whole (`string` / `bytes` it can).
pub(crate) fn type_contains_array_storage(entity: &Entity, ty: &Type, ctx: &EvmCtx) -> bool {
    contains_dynamic_storage(entity, ty, ctx, false)
}

fn contains_dynamic_storage(entity: &Entity, ty: &Type, ctx: &EvmCtx, bytes: bool) -> bool {
    match ty {
        Type::Simple(name) => {
            if name == "String" || name == "bytes" || name == "CamData" {
                return bytes;
            }
            let scope = declaring_scope(entity, name, ctx);
            scope
                .records
                .iter()
                .find(|r| r.name == *name)
                .is_some_and(|r| r.fields.iter().any(|f| contains_dynamic_storage(scope, &f.ty, ctx, bytes)))
        }
        Type::Generic(name, params) => {
            name == "Vec"
                || name == "HashMap"
                || params
                    .iter()
                    .any(|p| contains_dynamic_storage(entity, p, ctx, bytes))
        }
        Type::Tuple(items) => items
            .iter()
            .any(|t| contains_dynamic_storage(entity, t, ctx, bytes)),
        _ => false,
    }
}

/// The value a constructor writes to a member of type `ty` without a declared
/// default; empty when the zeroed storage already is that value.
pub(crate) fn default_value_entity(entity: &Entity, ty: &Type, ctx: &EvmCtx) -> String {
    default_value_in(entity, ty, ctx, Naming { own: "", inside: Some(entity) })
}

fn default_value_in(scope: &Entity, ty: &Type, ctx: &EvmCtx, names: Naming) -> String {
    match ty {
        Type::Simple(name) => {
            let scope = declaring_scope(scope, name, ctx);
            if let Some(rec) = scope.records.iter().find(|r| r.name == *name) {
                let fields = rec
                    .fields
                    .iter()
                    .map(|f| {
                        let mut value = default_value_in(scope, &f.ty, ctx, names);
                        if value.is_empty() {
                            // An empty `Vec` that a member needs no write for.
                            value = zero_value(scope, &f.ty, ctx, names);
                        }
                        format!("{}: {value}", sol_field_ident(&f.name))
                    })
                    .collect::<Vec<_>>()
                    .join(", ");
                return format!("{}({{{}}})", names.spell(scope, ctx, name.clone()), fields);
            }
            match scope.enums.iter().find(|e| e.name == *name) {
                // Phase EVM-4 J1: payload enums need a struct-literal
                // default; unit-only enums keep the simple `Enum.First`
                // form.
                Some(decl) if is_payload_enum(decl) => zero_value(scope, ty, ctx, names),
                Some(decl) => match decl.variants.first() {
                    Some(first) => format!("{}.{}", names.spell(scope, ctx, name.clone()), first.name),
                    None => "0".to_string(),
                },
                None => default_value(ty),
            }
        }
        Type::Generic(name, params) if name == "Vec" && !params.is_empty() => {
            if vec_empty_transform_needs_write(scope, ty, ctx) {
                zero_value(scope, ty, ctx, names)
            } else {
                String::new()
            }
        }
        Type::Generic(name, params) if name == "Option" && !params.is_empty() => zero_value(scope, ty, ctx, names),
        _ => default_value(ty),
    }
}

#[cfg(test)]
mod name_tests {
    use super::*;

    fn program(src: &str) -> Program {
        crate::ProgramParser::new().parse(src).expect("parses")
    }

    #[test]
    fn reserved_words_include_sized_types_but_not_globals() {
        for word in ["after", "partial", "default", "receive", "bytes32", "bytes1", "fixed128x18", "ufixed8x1", "address", "this", "super"] {
            assert!(sol_reserved_word(word), "{word}");
        }
        for word in ["bytes33", "bytes0", "bytesx", "fixed128", "fixedx18", "msg", "now", "max", "m_after"] {
            assert!(!sol_reserved_word(word), "{word}");
        }
    }

    #[test]
    fn record_fields_escape_only_reserved_words() {
        assert_eq!(sol_field_ident("after"), "__cbr_field_after");
        assert_eq!(sol_field_ident("bytes32"), "__cbr_field_bytes32");
        assert_eq!(sol_field_ident("_after"), "_after");
        assert_eq!(sol_field_ident("msg"), "msg");
        // Locals and parameters still rename globals they would shadow.
        assert_eq!(sol_sanitize_ident("msg"), "_msg");
        assert_eq!(sol_sanitize_ident("bytes32"), "_bytes32");
    }

    #[test]
    fn event_and_error_params_escape_only_refused_names() {
        assert_eq!(sol_abi_param_names(["after", "msg", "this", "amount"]), ["_after", "msg", "_this", "amount"]);
        assert_eq!(sol_abi_param_names(["after", "_after"]), ["_after", "_after_1"]);
    }

    #[test]
    fn helpers_move_aside_only_for_declared_source_names() {
        let p = program("pure fn _wadd(a: U256, b: U256) -> U256 { a }\nentity max { routes { #[factory_only] constructor() => [] } }");
        assert_eq!(helper_name("_wadd"), "_wadd", "no program installed");
        {
            let _names = FileScopeNames::install(&p);
            assert_eq!(helper_name("_wadd"), "__cbr_helper_wadd");
            assert_eq!(helper_name("_toUint64"), "_toUint64");
            // `max` is a source name, but `type(uint8).max` is Solidity's.
            assert_eq!(
                rename_helper_defs("function _wadd(uint8 x) pure { if (x > type(uint8).max) _wadd(x); }"),
                "function __cbr_helper_wadd(uint8 x) pure { if (x > type(uint8).max) __cbr_helper_wadd(x); }"
            );
        }
        assert_eq!(helper_name("_wadd"), "_wadd", "the previous program is restored");
    }
}
