// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! Lean codegen — Type → Lean type printer + default-value printer (P1.1).
//!
//! Mirrors `evm_types.rs` in spirit: a single entry point per concern,
//! routing primitives to BitVec and user-defined names to entity-scoped
//! identifiers (see [docs/PLAN_LEAN_TARGET.md](../../docs/PLAN_LEAN_TARGET.md) §P1.1).
//!
//! P1 collection types (`Vec<T>`, `HashMap<K,V>`, `Option<T>`) and any
//! other generics are *not* lowered here — they are intercepted upstream
//! by `validate::check_lean_target_compat` (rule `L1`). If one slips
//! through (e.g. inside a record we transitively pulled in), we fall
//! back to a `/- L1: <generic> -/ Cambrian.Unsupported` placeholder so
//! Lean refuses to build with a localized error rather than silently
//! coercing.

use super::super::LeanProfile;
use crate::ast::{EnumDecl, Program, Record, Type};

// Re-export kernel type-ordering (moved out of LeanCore in P2).
pub use crate::analysis::{order_type_items, TypeItem};

/// Fixed namespace under which program-scope (top-level, non-entity) user
/// types nest (B6, spec §15.11) on every profile, so they cannot clash with a
/// root Lean declaration (`Ordering`, `Stream`, …). The digest-zone
/// definition (§2) already reserves the `Cambrian` root, so
/// `Cambrian.Generated.Types.*` falls inside the pinned zone by construction
/// (same as the `Cambrian.Generated.Dispatch` opaques).
pub const PROGRAM_TYPES_NS: &str = "Cambrian.Generated.Types";

/// Namespace prefix (with trailing dot) of a program-scope type / enum-variant
/// reference: `Cambrian.Generated.Types.` on every profile. Shared by the
/// type-position resolver here and the enum-literal emitter in
/// `lean_expr.rs` so both agree on the qualified spelling.
pub fn program_type_ns_prefix(_use_predictable_profile: bool) -> String {
    format!("{}.", PROGRAM_TYPES_NS)
}

/// Type names the backend itself declares inside every entity namespace
/// (`structure State` / `structure Identity`) or spec namespace
/// (`inductive Action`). A bare user type with one of these names resolves
/// to the generated declaration instead.
const GENERATED_TYPE_NAMES: &[&str] = &["State", "Identity", "Action"];

/// Lean spelling of an entity-local record / enum name. A local type
/// cannot share a name with the entity's generated `State` / `Identity`
/// (same namespace), so those get a trailing underscore.
pub fn lean_local_type_name(name: &str) -> String {
    if name == "State" || name == "Identity" {
        format!("{}_", name)
    } else {
        name.to_string()
    }
}

/// Whether a bare reference to `name` would be captured by a generated
/// declaration of the same name.
pub fn is_generated_type_name(name: &str) -> bool {
    GENERATED_TYPE_NAMES.contains(&name)
}

/// Reference to a program-scope record / enum: always qualified with
/// [`PROGRAM_TYPES_NS`], which also keeps it apart from the per-entity
/// `State` / `Identity` / `Action`.
pub fn program_type_ref(name: &str, use_predictable_profile: bool) -> String {
    format!("{}{}", program_type_ns_prefix(use_predictable_profile), name)
}

/// The checked printer's frozen (R1) spelling of a program-scope type on the
/// predictable profile: bare, `_root_.` for a generated type name.
pub fn program_type_ref_predictable_checked(name: &str) -> String {
    if GENERATED_TYPE_NAMES.contains(&name) {
        format!("_root_.{}", name)
    } else {
        name.to_string()
    }
}

/// Context passed to type lowering so that user-defined names resolve
/// inside the enclosing entity namespace when applicable. The enclosing
/// entity's locally-declared records / enums / aliases are name-shadowed
/// from program-level ones (matches the source language's lexical scope).
pub struct LeanTypeCtx<'a> {
    pub program: &'a Program,
    /// Whether proof-assistance codegen is enabled for this run.
    pub proof_helpers: bool,
    /// When true, unsigned primitives lower to `Nat` and signed to `Int`
    /// instead of `BitVec` (project `lean.numerics: nat`).
    pub use_nat_numerics: bool,
    /// When true, BitVec `+`/`-`/`*` lower via `Cambrian.checkedAdd` etc.
    /// (`lean.numerics: overflow-panic`).
    pub overflow_panic: bool,
    /// When true, the predictable emission profile is active (project
    /// `lean.emission_profile: predictable`). B2: gates dropping `Repr` from
    /// emitted deriving lists.
    pub use_predictable_profile: bool,
    pub deterministic_addresses: bool,
    /// Optional enclosing entity name. When `Some`, names that match a
    /// *local* record/enum/alias on that entity are resolved to
    /// `<Entity>.<Name>`; otherwise top-level names resolve bare.
    pub entity_name: Option<&'a str>,
    /// Local records of the enclosing entity (subset of `program.records`).
    pub local_records: &'a [Record],
    /// Local enums of the enclosing entity (subset of `program.enums`).
    pub local_enums: &'a [EnumDecl],
    /// Local type aliases of the enclosing entity.
    pub local_aliases: &'a [crate::ast::TypeAlias],
}

impl<'a> LeanTypeCtx<'a> {
    /// Build a context with no enclosing entity (used for top-level
    /// pure fns / records / enums).
    pub fn top_level(program: &'a Program, profile: LeanProfile) -> Self {
        LeanTypeCtx {
            program,
            proof_helpers: profile.proof_helpers,
            use_nat_numerics: profile.nat_numerics,
            overflow_panic: profile.overflow_panic,
            use_predictable_profile: profile.predictable,
            deterministic_addresses: profile.deterministic_addresses,
            entity_name: None,
            local_records: &[],
            local_enums: &[],
            local_aliases: &[],
        }
    }

    /// Build a context for the named entity. Caller passes the locally
    /// declared records/enums/aliases (we don't resolve them here so
    /// the caller can compose them with project-merging later).
    pub fn for_entity(
        program: &'a Program,
        entity_name: &'a str,
        local_records: &'a [Record],
        local_enums: &'a [EnumDecl],
        local_aliases: &'a [crate::ast::TypeAlias],
        profile: LeanProfile,
    ) -> Self {
        LeanTypeCtx {
            program,
            proof_helpers: profile.proof_helpers,
            use_nat_numerics: profile.nat_numerics,
            overflow_panic: profile.overflow_panic,
            use_predictable_profile: profile.predictable,
            deterministic_addresses: profile.deterministic_addresses,
            entity_name: Some(entity_name),
            local_records,
            local_enums,
            local_aliases,
        }
    }

    /// The context a program-scope alias's target resolves in. Under the
    /// default profile that is the program scope, so an entity-local name
    /// cannot capture a name the program alias refers to; the predictable
    /// profile is frozen and keeps resolving it in the entity scope.
    fn alias_target_scope(&self) -> LeanTypeCtx<'a> {
        let program_scope = !self.use_predictable_profile;
        LeanTypeCtx {
            program: self.program,
            proof_helpers: self.proof_helpers,
            use_nat_numerics: self.use_nat_numerics,
            overflow_panic: self.overflow_panic,
            use_predictable_profile: self.use_predictable_profile,
            deterministic_addresses: self.deterministic_addresses,
            entity_name: if program_scope { None } else { self.entity_name },
            local_records: if program_scope { &[] } else { self.local_records },
            local_enums: if program_scope { &[] } else { self.local_enums },
            local_aliases: if program_scope { &[] } else { self.local_aliases },
        }
    }

    pub fn with_nat_numerics(mut self, on: bool) -> Self {
        self.use_nat_numerics = on;
        self
    }

    /// Recover the [`LeanProfile`] this context was seeded with.
    pub fn profile(&self) -> LeanProfile {
        LeanProfile {
            proof_helpers: self.proof_helpers,
            nat_numerics: self.use_nat_numerics,
            overflow_panic: self.overflow_panic,
            predictable: self.use_predictable_profile,
            deterministic_addresses: self.deterministic_addresses,
        }
    }
}

/// Lower a Cambrian `Type` to a Lean type expression string.
///
/// Returns the Lean source for the type. Always produces *something* —
/// unsupported shapes evaluate to a self-documenting placeholder so the
/// resulting Lean file still parses up to the point of use, where Lean
/// will fail with a clean error pointing at the bad type. Callers that
/// want hard upfront rejection should run the validator first.
pub fn lower_type(ty: &Type, ctx: &LeanTypeCtx<'_>) -> String {
    match ty {
        Type::Simple(name) => lower_simple(name, ctx),
        Type::Generic(name, params) => lower_generic(name, params, ctx),
        Type::Tuple(items) => lower_tuple(items, ctx),
        Type::TypedAddress(_) => "Cambrian.Address".to_string(),
    }
}

/// True when `name` is a Cambrian signed integer primitive (`i8`…`i128`).
pub fn is_signed_primitive(name: &str) -> bool {
    matches!(name, "i8" | "i16" | "i32" | "i64" | "i128" | "i256" | "int256" | "I256" | "isize")
}

/// True when `ty` resolves to a signed integer primitive (after alias inline).
pub fn type_is_signed(ty: &Type, ctx: &LeanTypeCtx<'_>) -> bool {
    match ty {
        Type::Simple(name) => {
            if is_signed_primitive(name) {
                return true;
            }
            if let Some(alias) = ctx.local_aliases.iter().find(|a| a.name == *name) {
                return type_is_signed(&alias.ty, ctx);
            }
            if let Some(alias) = ctx.program.type_aliases.iter().find(|a| a.name == *name) {
                return type_is_signed(&alias.ty, &ctx.alias_target_scope());
            }
            false
        }
        _ => false,
    }
}

fn lower_simple(name: &str, ctx: &LeanTypeCtx<'_>) -> String {
    if ctx.use_nat_numerics {
        return match name {
            "bool" => "Bool".to_string(),
            "i8" | "i16" | "i32" | "i64" | "i128" | "i256" | "int256" | "I256" | "isize" => "Int".to_string(),
            // `bytes32` is a full machine word, so the Lean model gives it
            // the same carrier as `U256`. `bytes4` cannot: a selector is a
            // four-byte tag compared for equality, and widening it would make
            // two different selectors equal after truncation.
            "u8" | "u16" | "u32" | "u64" | "u128" | "usize" | "U256" | "uint256" | "bytes32" => {
                "Nat".to_string()
            }
            "address" => "Cambrian.Address".to_string(),
            "pubkey" => "Cambrian.Pubkey".to_string(),
            // A selector is four bytes wide by definition — it is a tag, not a
            // quantity — so it stays fixed-width under `numerics: nat` for the
            // same reason `address` does.
            "bytes4" => "BitVec 32".to_string(),
            "String" | "string" => "String".to_string(),
            "bytes" | "CamData" => "Cambrian.Bytes".to_string(),
            other => resolve_user_type(other, ctx),
        };
    }
    match name {
        "bool" => "Bool".to_string(),
        "u8" => "BitVec 8".to_string(),
        "u16" => "BitVec 16".to_string(),
        "u32" => "BitVec 32".to_string(),
        "u64" => "BitVec 64".to_string(),
        "u128" => "BitVec 128".to_string(),
        "i8" => "BitVec 8".to_string(),
        "i16" => "BitVec 16".to_string(),
        "i32" => "BitVec 32".to_string(),
        "i64" => "BitVec 64".to_string(),
        "i128" => "BitVec 128".to_string(),
        "i256" | "int256" | "I256" => "BitVec 256".to_string(),
        "usize" => "Nat".to_string(),
        "U256" | "uint256" | "bytes32" => "Cambrian.U256".to_string(),
        "address" => "Cambrian.Address".to_string(),
        "pubkey" => "Cambrian.Pubkey".to_string(),
        "bytes4" => "BitVec 32".to_string(),
        "String" | "string" => "String".to_string(),
        "bytes" | "CamData" => "Cambrian.Bytes".to_string(),
        other => resolve_user_type(other, ctx),
    }
}

/// Resolve a user-defined type name against the local entity scope and
/// then the program scope. Type aliases are inlined (lowered to the
/// alias target) so that downstream code never sees an alias name.
fn resolve_user_type(name: &str, ctx: &LeanTypeCtx<'_>) -> String {
    if let Some(alias) = ctx.local_aliases.iter().find(|a| a.name == name) {
        return lower_type(&alias.ty, ctx);
    }
    if let Some(alias) = ctx.program.type_aliases.iter().find(|a| a.name == name) {
        if ctx.use_predictable_profile {
            return lower_type(&alias.ty, ctx);
        }
        // A program-scope alias names program-scope types, even where an
        // entity-local type of the same name is in scope.
        let top = LeanTypeCtx {
            entity_name: None,
            local_records: &[],
            local_enums: &[],
            local_aliases: &[],
            ..*ctx
        };
        return lower_type(&alias.ty, &top);
    }

    if ctx.local_records.iter().any(|r| r.name == name)
        || ctx.local_enums.iter().any(|e| e.name == name)
    {
        match ctx.entity_name {
            Some(entity) => format!("{}.{}", entity, lean_local_type_name(name)),
            None => lean_local_type_name(name),
        }
    } else if ctx.program.records.iter().any(|r| r.name == name)
        || ctx.program.enums.iter().any(|e| e.name == name)
    {
        // Program-scope (top-level, non-entity) user type: nests under
        // `Cambrian.Generated.Types` (B6).
        program_type_ref(name, ctx.use_predictable_profile)
    } else {
        // Unknown identifier: emit it bare and let Lean report the
        // missing definition. Validator should catch most of these
        // (the bare name escaped without resolving).
        name.to_string()
    }
}

fn lower_generic(name: &str, params: &[Type], ctx: &LeanTypeCtx<'_>) -> String {
    match name {
        "Vec" if params.len() == 1 => {
            format!("List ({})", lower_type(&params[0], ctx))
        }
        "HashMap" if params.len() == 2 => {
            format!(
                "Cambrian.AddressMap ({}) ({})",
                lower_type(&params[0], ctx),
                lower_type(&params[1], ctx),
            )
        }
        "Option" if params.len() == 1 => {
            format!("Option ({})", lower_type(&params[0], ctx))
        }
        _ => {
            let inner: Vec<String> = params.iter().map(|t| lower_type(t, ctx)).collect();
            format!(
                "/- unsupported generic '{}<{}>' -/ Cambrian.Unsupported",
                name,
                inner.join(", "),
            )
        }
    }
}

fn lower_tuple(items: &[Type], ctx: &LeanTypeCtx<'_>) -> String {
    if items.is_empty() {
        // Empty tuple = unit-equivalent. Lean has Unit.
        return "Unit".to_string();
    }
    if items.len() == 1 {
        // 1-tuple is just the inner type (matches Cambrian semantics).
        return lower_type(&items[0], ctx);
    }
    let parts: Vec<String> = items.iter().map(|t| lower_type(t, ctx)).collect();
    format!("({})", parts.join(" × "))
}

/// Build a Lean *value* expression that produces the canonical default
/// for `ty`. Matches the implicit defaults Cambrian assigns to
/// non-identity members declared without a `=` clause. Used by
/// `lean_entity::gen_state_default` to populate `State.default`.
///
/// Unknown shapes fall back to a self-documenting placeholder so the
/// generated file still pretty-prints — Lean will fail at use-site if
/// the placeholder is ever evaluated.
pub fn default_for_type(ty: &Type, ctx: &LeanTypeCtx<'_>) -> String {
    match ty {
        Type::Simple(name) => default_for_simple(name, ctx),
        Type::Generic(name, params) => match name.as_str() {
            "Vec" if params.len() == 1 => "[]".to_string(),
            "HashMap" if params.len() == 2 => "Cambrian.AddressMap.empty".to_string(),
            "Option" if params.len() == 1 => "Option.none".to_string(),
            _ => "Cambrian.Unsupported.default".to_string(),
        },
        Type::Tuple(items) => {
            if items.is_empty() {
                return "()".to_string();
            }
            if items.len() == 1 {
                return default_for_type(&items[0], ctx);
            }
            let parts: Vec<String> = items.iter().map(|t| default_for_type(t, ctx)).collect();
            format!("({})", parts.join(", "))
        }
        Type::TypedAddress(_) => "0#160".to_string(),
    }
}

fn default_for_simple(name: &str, ctx: &LeanTypeCtx<'_>) -> String {
    if ctx.use_nat_numerics {
        match name {
            "bool" => return "false".to_string(),
            "i8" | "i16" | "i32" | "i64" | "i128" | "i256" | "int256" | "I256" | "isize" => return "(0 : Int)".to_string(),
            "u8" | "u16" | "u32" | "u64" | "u128" | "usize" | "U256" | "uint256" | "bytes32" => {
                return "0".to_string()
            }
            "address" => return "0#160".to_string(),
            "pubkey" => return "0#256".to_string(),
            "bytes4" => return "0#32".to_string(),
            "String" | "string" => return "\"\"".to_string(),
            "bytes" | "CamData" => return "Cambrian.Bytes.empty".to_string(),
            _ => {}
        }
    }
    match name {
        "bool" => "false".to_string(),
        "u8" | "i8" => "0#8".to_string(),
        "u16" | "i16" => "0#16".to_string(),
        "u32" | "i32" => "0#32".to_string(),
        "u64" | "i64" => "0#64".to_string(),
        "u128" | "i128" => "0#128".to_string(),
        "usize" => "0".to_string(),
        "U256" | "uint256" | "bytes32" | "i256" | "int256" | "I256" => "0#256".to_string(),
        "address" => "0#160".to_string(),
        "pubkey" => "0#256".to_string(),
        "bytes4" => "0#32".to_string(),
        "String" | "string" => "\"\"".to_string(),
        "bytes" | "CamData" => "Cambrian.Bytes.empty".to_string(),
        other => default_for_user_type(other, ctx),
    }
}

fn default_for_user_type(name: &str, ctx: &LeanTypeCtx<'_>) -> String {
    if let Some(alias) = ctx.local_aliases.iter().find(|a| a.name == name) {
        return default_for_type(&alias.ty, ctx);
    }
    if let Some(alias) = ctx.program.type_aliases.iter().find(|a| a.name == name) {
        return default_for_type(&alias.ty, &ctx.alias_target_scope());
    }

    if let Some(rec) = ctx
        .local_records
        .iter()
        .find(|r| r.name == name)
        .or_else(|| ctx.program.records.iter().find(|r| r.name == name))
    {
        let qualified = match ctx.entity_name {
            Some(entity) if ctx.local_records.iter().any(|r| r.name == name) => {
                format!("{}.{}", entity, lean_local_type_name(name))
            }
            // Program-scope record: escrow (B6) nests under
            // `Cambrian.Generated.Types`; legacy stays bare.
            _ => program_type_ref(name, ctx.use_predictable_profile),
        };
        if rec.fields.is_empty() {
            return format!("({} :=)", qualified); // ill-shaped but never reached for empty records
        }
        let field_inits: Vec<String> = rec
            .fields
            .iter()
            .map(|f| format!("{} := {}", lean_field_ident(&f.name), default_for_type(&f.ty, ctx)))
            .collect();
        return format!("({{ {} }} : {})", field_inits.join(", "), qualified);
    }

    if let Some(en) = ctx
        .local_enums
        .iter()
        .find(|e| e.name == name)
        .or_else(|| ctx.program.enums.iter().find(|e| e.name == name))
    {
        let qualified = match ctx.entity_name {
            Some(entity) if ctx.local_enums.iter().any(|e| e.name == name) => {
                format!("{}.{}", entity, lean_local_type_name(name))
            }
            // Program-scope enum: escrow (B6) nests under
            // `Cambrian.Generated.Types`; legacy stays bare.
            _ => program_type_ref(name, ctx.use_predictable_profile),
        };
        let Some(first) = en.variants.first() else {
            // Empty enum: not constructable. Emit a self-documenting
            // placeholder; Lean will reject when it's used.
            return format!("(panic! \"empty enum {}\")", qualified);
        };
        if first.fields.is_empty() {
            return format!("{}.{}", qualified, lean_enum_ctor(&first.name));
        }
        let parts: Vec<String> = first
            .fields
            .iter()
            .map(|t| default_for_type(t, ctx))
            .collect();
        return format!(
            "{}.{} {}",
            qualified,
            lean_enum_ctor(&first.name),
            parts.join(" "),
        );
    }

    // Unknown — emit a placeholder that is obviously broken. Validator
    // should have caught this upstream.
    format!("(/- unknown type '{}' in default -/ default)", name)
}

/// Lower an enum variant constructor name. Lean enforces that
/// constructor names start with a lower-case letter when written in
/// dot-notation (e.g. `MyEnum.foo`). Source variants conventionally
/// use `PascalCase`, so we lower-case the leading character.
pub fn sanitize_variant(name: &str) -> String {
    let mut chars = name.chars();
    match chars.next() {
        Some(first) => {
            let mut out = String::with_capacity(name.len());
            for c in first.to_lowercase() {
                out.push(c);
            }
            out.push_str(chars.as_str());
            out
        }
        None => name.to_string(),
    }
}

/// Names Lean itself declares inside an inductive type's namespace
/// (`Payload.rec`, `Payload.casesOn`, the derived `Payload.ofNat`, …).
const INDUCTIVE_COMPANIONS: &[&str] = &[
    "rec", "recOn", "casesOn", "noConfusion", "noConfusionType", "ctorIdx", "ctorElim",
    "ctorElimType", "ofNat", "ofNat_ctorIdx", "toCtorIdx", "below", "brecOn", "binductionOn",
    "ibelow", "mk",
];

/// Lean constructor name of a Cambrian enum variant.
///
/// The frozen predictable profile lowers the first character only
/// ([`sanitize_variant`]). The default profile keeps that spelling for a
/// variant written with a capital, quotes it when it is a Lean keyword
/// (`Match` → `«match»`) and keeps the source spelling when it would be a
/// companion Lean declares itself (`Rec` stays `Rec`); any other variant
/// (`foo`, `_x`) gets a prime, which no lowered capital spelling has, so
/// `Foo` and `foo` stay distinct.
pub fn lean_enum_ctor(name: &str) -> String {
    if super::super::use_predictable_profile() {
        return sanitize_variant(name);
    }
    if !name.chars().next().is_some_and(char::is_uppercase) {
        return format!("{name}'");
    }
    let lowered = sanitize_variant(name);
    if INDUCTIVE_COMPANIONS.contains(&lowered.as_str()) {
        name.to_string()
    } else if is_lean_reserved_keyword(&lowered) {
        format!("«{lowered}»")
    } else {
        lowered
    }
}

/// Lean 4 keywords that cannot appear as bare structure-field or binder
/// names in generated code (e.g. `Permission.end` breaks parsing).
fn is_legacy_reserved_keyword(name: &str) -> bool {
    matches!(
        name,
        "local"
            | "attribute"
            | "universe"
            | "deriving"
            | "extends"
            | "from"
            | "at"
            | "scoped"
            | "calc"
            | "suffices"
            | "nomatch"
            | "nofun"
            | "termination_by"
            | "decreasing_by"
            | "omit"
            | "include"
            | "set_option"
            | "open"
            | "variable"
            | "section"
            | "namespace"
            | "export"
            | "public"
            | "private"
            | "protected"
            | "noncomputable"
            | "partial"
            | "unsafe"
            | "mutual"
            | "opaque"
            | "abbrev"
            | "example"
            | "axiom"
            | "instance"
            | "class"
            | "structure"
            | "inductive"
            | "theorem"
            | "def"
            | "where"
            | "let"
            | "in"
            | "if"
            | "then"
            | "else"
            | "match"
            | "with"
            | "fun"
            | "do"
            | "return"
            | "for"
            | "by"
            | "have"
            | "show"
            | "sorry"
            | "admit"
            | "meta"
            | "infix"
            | "postfix"
            | "prefix"
            | "notation"
            | "macro"
            | "elab"
            | "syntax"
            | "derive"
            | "aux"
            | "builtin"
            | "end"
            | "import"
            | "unless"
            | "break"
            | "continue"
            | "mut"
            | "try"
            | "catch"
            | "finally"
            | "initialize"
            | "builtin_initialize"
            | "declare_syntax_cat"
            | "macro_rules"
            | "elab_rules"
            | "simproc"
            | "grind_pattern"
            | "binder_predicate"
            | "unif_hint"
            | "dsimproc"
            | "infixl"
            | "infixr"
            | "nonrec"
    )
}

/// The predictable profile's (frozen, R1) spelling of a Cambrian field /
/// binder: `s` / `w` / `inst` / `ctx` append `_p`, the keywords above append
/// `_`. Not injective and the keyword list is incomplete; kept byte-for-byte
/// for the predictable emission and its predictor.
pub fn lean_safe_ident_predictable(name: &str) -> String {
    match name {
        "s" | "w" | "inst" | "ctx" => format!("{}_p", name),
        _ if is_legacy_reserved_keyword(name) => format!("{}_", name),
        _ => name.to_string(),
    }
}

/// Every alphanumeric token of the Lean grammar the generated modules see
/// (Lean 4.29.1 with `import Lean`, read from `Lean.Parser.getTokenTable`).
/// None of these can be written as a bare identifier.
const LEAN_TOKENS: &[&str] = &[
    "Prop", "Sort", "StateRefT", "Type", "abbrev", "add_decl_doc", "assert_not_exists",
    "assert_not_imported", "at", "attribute", "aux_def", "axiom", "bif", "binder_predicate",
    "break", "builtin_dsimproc", "builtin_dsimproc_decl", "builtin_grind_propagator",
    "builtin_initialize", "builtin_simproc", "builtin_simproc_decl", "by", "by_elab", "calc",
    "catch", "class", "coinductive", "coinductive_fixpoint", "continue", "dbg_trace",
    "declare_bitwise_int_theorems", "declare_bitwise_uint_theorems",
    "declare_command_config_elab", "declare_config_elab", "declare_config_getter",
    "declare_eval_bin", "declare_eval_bin_bitwise", "declare_eval_bin_bool_pred",
    "declare_int_theorems", "declare_simp_like_tactic", "declare_sint_simprocs",
    "declare_syntax_cat", "declare_uint_simprocs", "declare_uint_theorems", "decreasing_by",
    "def", "deriving", "do", "docs_to_verso", "dsimproc", "dsimproc_decl", "elab", "elab_rules",
    "elab_stx_quot", "else", "end", "eval_prec", "eval_prio", "example", "exists", "export",
    "extends", "finally", "for", "forall", "from", "fun", "generalizing", "grind_annotated",
    "grind_pattern", "grind_propagator", "have", "haveI", "hiding", "if", "import", "in",
    "include", "include_str", "inductive", "inductive_fixpoint", "inferInstanceAs", "infix",
    "infixl", "infixr", "init_grind_norm", "init_quot", "initialize", "instance",
    "leading_parser", "let", "letI", "let_delayed", "let_expr", "let_fun", "let_tmp", "local",
    "logNamedError", "logNamedErrorAt", "logNamedWarning", "logNamedWarningAt", "macro",
    "macro_rules", "match", "match_expr", "matches", "max_prec", "meta", "mod_cast", "mut",
    "mutual", "namespace", "nat_lit", "no_index", "nofun", "nomatch", "noncomputable", "nonrec",
    "norm_cast_add_elim", "notation", "omit", "opaque", "open", "partial", "partial_fixpoint",
    "postfix", "prefix", "private", "protected", "public", "recommended_spelling",
    "register_builtin_option", "register_error_explanation", "register_grind_attr",
    "register_label_attr", "register_linter_set", "register_option", "register_parser_alias",
    "register_simp_attr", "register_tactic_tag", "renaming", "repeat", "reprove", "return",
    "run_cmd", "run_elab", "run_meta", "scoped", "seal", "section", "set_library_suggestions",
    "set_option", "show", "show_panel_widgets", "show_term", "show_term_elab", "simproc",
    "simproc_decl", "sorry", "structure", "suffices", "syntax", "tactic_alt",
    "tactic_extension", "tactic_name", "tactic_tag", "termination_by", "test_extern", "then",
    "theorem", "throwError", "throwErrorAt", "throwNamedError", "throwNamedErrorAt",
    "trailing_parser", "try", "unif_hint", "universe", "unless", "unsafe", "unseal", "until",
    "using", "variable", "where", "while", "with", "with_annotate_term", "with_weak_namespace",
    "without_expected_type",
];

/// Whether `name` is a keyword under the active profile.
fn is_lean_reserved_keyword(name: &str) -> bool {
    if super::super::use_predictable_profile() {
        is_legacy_reserved_keyword(name)
    } else {
        LEAN_TOKENS.contains(&name) || is_legacy_reserved_keyword(name)
    }
}

/// Binders the generated code owns in every route and spec body.
const CODEGEN_BINDERS: &[&str] = &["s", "w", "inst", "ctx"];

/// Names the generated invariant specification binds or refers to inside
/// the scope of a source binder (action parameters, `track` lets, check
/// lets): the role identities `inst_<role>`, the sender selector, the trace
/// and its accumulator, and the trace helpers.
const SPEC_GENERATED_NAMES: &[&str] = &[
    "sender_idx", "senders", "default", "trace", "acc", "accInit", "accUpdate", "finalAcc", "ctx_trace",
    "runTrace", "traceValid", "stepValid", "step", "Action", "TraceAcc",
];

/// Names, and prefixes of numbered names, bound around a call and its checks
/// in any statement: a test, a property or an invariant.
const STATEMENT_NAMES: &[&str] = &["pair", "w_view"];
const STATEMENT_PREFIXES: &[&str] = &["_result_", "events_", "calls_", "thrown_", "__e"];

/// Which generated names a source binder has to stay apart from.
#[derive(Clone, Copy, PartialEq)]
enum Hygiene {
    Off,
    /// [`STATEMENT_NAMES`] and [`STATEMENT_PREFIXES`].
    Statement,
    /// Those, [`SPEC_GENERATED_NAMES`] and `inst_*`.
    Invariant,
}

impl Hygiene {
    fn generated(self, name: &str) -> bool {
        let statement = || STATEMENT_NAMES.contains(&name) || STATEMENT_PREFIXES.iter().any(|p| name.starts_with(p));
        match self {
            Hygiene::Off => false,
            Hygiene::Statement => statement(),
            Hygiene::Invariant => {
                statement() || SPEC_GENERATED_NAMES.contains(&name) || name.starts_with("inst_")
            }
        }
    }
}

thread_local! {
    static SPEC_HYGIENE: std::cell::Cell<Hygiene> = const { std::cell::Cell::new(Hygiene::Off) };
}

/// While alive, source binders are kept apart from the generated names of the
/// specification being printed. Off on the frozen predictable profile.
pub(crate) struct SpecHygiene(Hygiene);

impl SpecHygiene {
    /// Inside an invariant specification.
    pub(crate) fn begin() -> Self {
        Self::enter(Hygiene::Invariant)
    }

    /// Inside the statement of a test or a property.
    pub(crate) fn statement() -> Self {
        Self::enter(Hygiene::Statement)
    }

    fn enter(names: Hygiene) -> Self {
        let names = if super::super::use_predictable_profile() { Hygiene::Off } else { names };
        SpecHygiene(SPEC_HYGIENE.with(|c| c.replace(names)))
    }
}

impl Drop for SpecHygiene {
    fn drop(&mut self) {
        SPEC_HYGIENE.with(|c| c.set(self.0));
    }
}

fn strip_repeated<'a>(name: &'a str, suffix: &str) -> Option<&'a str> {
    let mut stem = name.strip_suffix(suffix)?;
    while let Some(shorter) = stem.strip_suffix(suffix) {
        stem = shorter;
    }
    Some(stem)
}

/// Lean spelling of a Cambrian record field, or of a name that is only ever
/// written after a dot. A codegen binder (`s`, …) appends `_p` and a Lean
/// keyword appends `_`; a source name that already has one of these escaped
/// shapes (`s_p`, `until_`) gets a prime, which no Cambrian identifier
/// contains, so the map is injective.
pub fn lean_field_ident(name: &str) -> String {
    if super::super::use_predictable_profile() {
        return lean_safe_ident_predictable(name);
    }
    if CODEGEN_BINDERS.contains(&name) {
        return format!("{name}_p");
    }
    if is_lean_reserved_keyword(name) {
        return format!("{name}_");
    }
    let escaped_binder = strip_repeated(name, "_p").is_some_and(|s| CODEGEN_BINDERS.contains(&s));
    let escaped_keyword = strip_repeated(name, "_").is_some_and(is_lean_reserved_keyword);
    if escaped_binder || escaped_keyword {
        return format!("{name}'");
    }
    name.to_string()
}

/// Map a Cambrian route-param / let / capture identifier to a Lean binder
/// that doesn't collide with the codegen's reserved names or Lean keywords
/// ([`lean_field_ident`]). Inside a specification ([`SpecHygiene`]) a name
/// the generated code of that specification also binds or refers to
/// (`inst_<role>`, `sender_idx`, `acc`, `runTrace`, …) is primed as well.
pub fn lean_safe_ident(name: &str) -> String {
    let out = lean_field_ident(name);
    // `inst_*` primes even when already escaped (`inst` → `inst_p'`), so a
    // role named `p` (binder `inst_p`) cannot capture it; the map stays
    // injective because a primed `inst_*` name is again an `inst_*` name.
    if SPEC_HYGIENE.with(|c| c.get()).generated(&out) {
        return format!("{out}'");
    }
    out
}

/// A Cambrian declaration name (route, transform, theorem) as a Lean
/// declaration name: a Lean keyword is quoted as `«name»`, which cannot
/// collide with another Cambrian name.
pub fn lean_decl_ident(name: &str) -> String {
    if is_lean_reserved_keyword(name) {
        format!("«{}»", name)
    } else {
        name.to_string()
    }
}

/// Like [`lean_safe_ident`], but leaves the fire-and-forget binder `_` alone.
pub fn lean_safe_bind(name: &str) -> String {
    if name == "_" {
        "_".to_string()
    } else {
        lean_safe_ident(name)
    }
}

/// Quote a Lean string literal, escaping `\` and `"` only. P1's
/// `String` literals are user-supplied and never embedded into types,
/// so we keep the escape table minimal.
pub fn lean_string_literal(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for c in s.chars() {
        match c {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            '\r' => out.push_str("\\r"),
            other => out.push(other),
        }
    }
    out.push('"');
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::{Program, Span, Type, TypeAlias};

    fn empty_program() -> Program {
        Program {
            imports: vec![],
            file_imports: vec![],
            pure_fns: vec![],
            type_aliases: vec![],
            records: vec![],
            enums: vec![],
            entities: vec![],
            extern_entities: vec![],
            tests: vec![],
            properties: vec![],
            fuzz_tests: vec![],
            invariants: vec![],
            events: vec![],
            errors: vec![],
            libraries: vec![],
            using_decls: vec![],
        }
    }

    #[test]
    fn primitives_lower_to_bitvec() {
        let p = empty_program();
        let ctx = LeanTypeCtx::top_level(&p, LeanProfile::DEFAULT);
        assert_eq!(lower_type(&Type::Simple("u64".into()), &ctx), "BitVec 64");
        assert_eq!(lower_type(&Type::Simple("u128".into()), &ctx), "BitVec 128");
        assert_eq!(lower_type(&Type::Simple("i32".into()), &ctx), "BitVec 32");
        assert_eq!(
            lower_type(&Type::Simple("U256".into()), &ctx),
            "Cambrian.U256"
        );
        assert_eq!(
            lower_type(&Type::Simple("uint256".into()), &ctx),
            "Cambrian.U256"
        );
        assert_eq!(
            lower_type(&Type::Simple("address".into()), &ctx),
            "Cambrian.Address"
        );
        assert_eq!(
            lower_type(&Type::Simple("pubkey".into()), &ctx),
            "Cambrian.Pubkey"
        );
        assert_eq!(lower_type(&Type::Simple("bool".into()), &ctx), "Bool");
        assert_eq!(lower_type(&Type::Simple("String".into()), &ctx), "String");
        assert_eq!(
            lower_type(&Type::Simple("bytes".into()), &ctx),
            "Cambrian.Bytes"
        );
    }

    #[test]
    fn nat_mode_signed_lowers_to_int() {
        let p = empty_program();
        let ctx = LeanTypeCtx::top_level(&p, LeanProfile::DEFAULT).with_nat_numerics(true);
        assert_eq!(lower_type(&Type::Simple("u64".into()), &ctx), "Nat");
        assert_eq!(lower_type(&Type::Simple("U256".into()), &ctx), "Nat");
        assert_eq!(lower_type(&Type::Simple("i32".into()), &ctx), "Int");
        assert_eq!(lower_type(&Type::Simple("i64".into()), &ctx), "Int");
        assert_eq!(default_for_type(&Type::Simple("i8".into()), &ctx), "(0 : Int)");
        assert_eq!(default_for_type(&Type::Simple("u8".into()), &ctx), "0");
        assert!(type_is_signed(&Type::Simple("i16".into()), &ctx));
        assert!(!type_is_signed(&Type::Simple("u16".into()), &ctx));
    }

    #[test]
    fn typed_address_lowers_to_address() {
        let p = empty_program();
        let ctx = LeanTypeCtx::top_level(&p, LeanProfile::DEFAULT);
        assert_eq!(
            lower_type(&Type::TypedAddress("Vault".into()), &ctx),
            "Cambrian.Address"
        );
    }

    #[test]
    fn tuple_lowers_to_product() {
        let p = empty_program();
        let ctx = LeanTypeCtx::top_level(&p, LeanProfile::DEFAULT);
        let ty = Type::Tuple(vec![
            Type::Simple("u8".into()),
            Type::Simple("U256".into()),
            Type::Simple("bool".into()),
        ]);
        assert_eq!(lower_type(&ty, &ctx), "(BitVec 8 × Cambrian.U256 × Bool)");
    }

    #[test]
    fn type_alias_inlines_target() {
        let mut p = empty_program();
        p.type_aliases.push(TypeAlias {
            name: "TokenId".into(),
            ty: Type::Simple("u64".into()),
            span: Span::none(),
        });
        let ctx = LeanTypeCtx::top_level(&p, LeanProfile::DEFAULT);
        assert_eq!(
            lower_type(&Type::Simple("TokenId".into()), &ctx),
            "BitVec 64"
        );
    }

    #[test]
    fn unknown_generic_emits_l1_placeholder() {
        let p = empty_program();
        let ctx = LeanTypeCtx::top_level(&p, LeanProfile::DEFAULT);
        // `Vec` / `HashMap` / `Option` are lifted (P4); any *other*
        // generic name should still hit the L1 placeholder.
        let ty = Type::Generic("MyOddGeneric".into(), vec![Type::Simple("u8".into())]);
        let s = lower_type(&ty, &ctx);
        assert!(
            s.contains("Cambrian.Unsupported"),
            "expected Unsupported marker in {}",
            s
        );
        assert!(s.contains("MyOddGeneric"), "expected generic name in {}", s);
    }

    #[test]
    fn defaults_match_primitives() {
        let p = empty_program();
        let ctx = LeanTypeCtx::top_level(&p, LeanProfile::DEFAULT);
        assert_eq!(default_for_type(&Type::Simple("u64".into()), &ctx), "0#64");
        assert_eq!(
            default_for_type(&Type::Simple("address".into()), &ctx),
            "0#160"
        );
        assert_eq!(
            default_for_type(&Type::Simple("U256".into()), &ctx),
            "0#256"
        );
        assert_eq!(
            default_for_type(&Type::Simple("bool".into()), &ctx),
            "false"
        );
    }

    #[test]
    fn sanitize_variant_lowercases_first() {
        assert_eq!(sanitize_variant("Created"), "created");
        assert_eq!(sanitize_variant("STATE_FOO"), "sTATE_FOO");
        assert_eq!(sanitize_variant(""), "");
    }

    #[test]
    fn lean_safe_ident_escapes_codegen_and_lean_reserved_names() {
        assert_eq!(lean_safe_ident("s"), "s_p");
        assert_eq!(lean_safe_ident("end"), "end_");
        assert_eq!(lean_safe_ident("start"), "start");
        assert_eq!(lean_safe_ident("structure"), "structure_");
        assert_eq!(lean_safe_ident("local"), "local_");
        assert_eq!(lean_decl_ident("local"), "«local»");
        // Every Lean token is escaped, injectively.
        assert_eq!(lean_field_ident("until"), "until_");
        assert_eq!(lean_field_ident("until_"), "until_'");
        assert_eq!(lean_field_ident("s_p"), "s_p'");
        assert_eq!(lean_decl_ident("seal"), "«seal»");
        // Enum constructors stay distinct and never meet Lean's companions.
        assert_eq!(lean_enum_ctor("Foo"), "foo");
        assert_eq!(lean_enum_ctor("foo"), "foo'");
        assert_eq!(lean_enum_ctor("Rec"), "Rec");
        assert_eq!(lean_enum_ctor("Match"), "«match»");
        // Inside an invariant specification, generated binders are kept apart.
        {
            let _scope = SpecHygiene::begin();
            assert_eq!(lean_safe_ident("acc"), "acc'");
            assert_eq!(lean_safe_ident("inst_left"), "inst_left'");
            assert_eq!(lean_safe_ident("inst"), "inst_p'");
            assert_eq!(lean_safe_ident("inst_p"), "inst_p''");
            assert_eq!(lean_safe_ident("value"), "value");
        }
        assert_eq!(lean_safe_ident("acc"), "acc");
        assert_eq!(lean_decl_ident("s"), "s");
        assert_eq!(lean_decl_ident("bump"), "bump");
    }
}
