// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! EVM codegen — per-program context (replaces program-scoped thread-locals).

use std::cell::RefCell;
use std::collections::{HashMap, HashSet};

use crate::ast::{Entity, EnumDecl, Expr, ExprKind, Program, PureFn, Record, Type};

use super::state::is_payload_enum;
use super::types::is_mapping_type;
use crate::codegen::solidity::evm::analysis::build_hashmap_exists_sidecar_keys;

thread_local! {
    /// Test-codegen bridge: `generate_evm_tests` sets this once per program
    /// so helpers can call `gen_expr` without threading `&EvmCtx` through
    /// every private helper. Main Solidity codegen threads `&EvmCtx` explicitly.
    static ACTIVE_CTX: RefCell<Option<EvmCtx>> = RefCell::new(None);
}


/// Program-scoped data for one `gen_evm_solidity` invocation.
#[derive(Clone)]
pub struct EvmCtx {
    pub deterministic: bool,
    /// When false, constructors omit `payable` and factory CREATE2 uses `value: 0`.
    pub allow_constructor_payable: bool,
    /// Upgradeable entities (`evm.uups_entities` / `evm.erc1822_entities`);
    /// empty unless a project opts in.
    pub upgrades: crate::project::UpgradePlan,
    pub pure_fn_exists_params: HashMap<String, Vec<(usize, String)>>,
    pub pure_fn_inner_exists_params: HashMap<String, Vec<(usize, String)>>,
    /// HashMap params whose body iterates via `.keys()` / `.fold()` / etc.
    pub pure_fn_keys_params: HashMap<String, Vec<(usize, String)>>,
    pub program_enums: HashSet<String>,
    /// Program-scope `record` names (PM-002): members typed as these must
    /// lower to the struct name, not silent `uint256` erasure.
    pub program_records: HashSet<String>,
    pub enum_decls: HashMap<String, EnumDecl>,
    /// Entity-scope enums by (entity, name).
    pub entity_enums: HashMap<(String, String), EnumDecl>,
    /// Entity name → an entity that holds only its records and enums, and the
    /// same for the program (key `""`): the scope a type's fields are named in.
    type_scopes: std::sync::Arc<HashMap<String, Entity>>,
    /// `Option` payloads only the checked IR knows; empty until the caller
    /// fills it from the checked program.
    pub checked_options: super::option::CheckedOptions,
    /// Program + entity record decls for default zero-init / layout helpers.
    pub record_decls: HashMap<String, Record>,
    pub solidity_import_entities: HashSet<String>,
    /// Entity name → mapping members that carry an `_exists` sidecar.
    /// Decided once here so the declaration, the insert/update lowering
    /// and the remove lowering cannot disagree: a sidecar that is
    /// declared and read but never written makes every `.exists(k)`
    /// answer false forever.
    pub members_with_exists: HashMap<String, HashSet<String>>,
    /// `"{entity}::{member}"` for HashMap members that need a `_keys` sidecar
    /// (includes transitive propagation through pure-fn callees).
    pub hashmap_iterated_members: HashSet<String>,
    /// `"{entity}::{member}"` for two-level maps whose inner map reaches a
    /// pure fn parameter read with `.exists`.
    pub inner_exists_members: HashSet<String>,
    /// Foundry test harness: `Entity.address(...)` uses `_cambrianFactory.predict*`.
    pub test_harness: bool,
    /// Entity name → declared `const` member names (LG-014 EVM foreign-const libraries).
    pub entity_const_names: HashMap<String, HashSet<String>>,
}

impl EvmCtx {

    /// The upgrade policy of `entity`, when it is deployed behind a proxy.
    pub fn upgrade_policy(&self, entity: &str) -> Option<crate::project::UpgradePolicy> {
        self.upgrades.policy(entity)
    }

    pub fn build(program: &Program, deterministic: bool, allow_constructor_payable: bool) -> Self {
        let (pure_fn_exists_params, pure_fn_inner_exists_params) = build_pure_fn_exists_params(program);
        let pure_fn_keys_params = build_pure_fn_keys_params(program);

        let mut program_enums = HashSet::new();
        for e in &program.enums {
            program_enums.insert(e.name.clone());
        }

        let mut program_records = HashSet::new();
        for r in &program.records {
            program_records.insert(r.name.clone());
        }

        let mut enum_decls = HashMap::new();
        for e in &program.enums {
            enum_decls.insert(e.name.clone(), e.clone());
        }
        // A program declaration keeps its name here; an entity's own enum or
        // record of the same name is found through the entity (`is_entity_enum`).
        for entity in &program.entities {
            for e in &entity.enums {
                enum_decls.entry(e.name.clone()).or_insert_with(|| e.clone());
            }
        }

        let mut record_decls = HashMap::new();
        for r in &program.records {
            record_decls.insert(r.name.clone(), r.clone());
        }
        for entity in &program.entities {
            for r in &entity.records {
                record_decls.entry(r.name.clone()).or_insert_with(|| r.clone());
            }
        }

        let mut solidity_import_entities = HashSet::new();
        for ext in &program.extern_entities {
            if ext.solidity_import.is_some() {
                solidity_import_entities.insert(ext.name.clone());
            }
        }

        let mut members_with_exists: HashMap<String, HashSet<String>> = HashMap::new();
        for key in build_hashmap_exists_sidecar_keys(program, &pure_fn_keys_params, &pure_fn_exists_params) {
            if let Some((entity, member)) = key.split_once("::") {
                members_with_exists
                    .entry(entity.to_string())
                    .or_default()
                    .insert(member.to_string());
            }
        }

        let hashmap_iterated_members =
            crate::codegen::solidity::evm::analysis::build_hashmap_iterated_member_keys(
                program,
                &pure_fn_keys_params,
            );

        let inner_exists_members =
            crate::codegen::solidity::evm::analysis::build_inner_exists_member_keys(
                program,
                &pure_fn_exists_params,
                &pure_fn_inner_exists_params,
            );

        let mut entity_const_names: HashMap<String, HashSet<String>> = HashMap::new();
        for entity in &program.entities {
            if entity.constants.is_empty() {
                continue;
            }
            entity_const_names.insert(
                entity.name.clone(),
                entity.constants.iter().map(|c| c.name.clone()).collect(),
            );
        }

        let entity_enums = program
            .entities
            .iter()
            .flat_map(|x| x.enums.iter().map(|e| ((x.name.clone(), e.name.clone()), e.clone())))
            .collect();
        let scope = |name: &str, records: &[Record], enums: &[EnumDecl]| {
            let mut e = super::library::synthetic_entity("types");
            e.name = name.to_owned();
            e.records = records.to_vec();
            e.enums = enums.to_vec();
            (name.to_owned(), e)
        };
        let type_scopes = program
            .entities
            .iter()
            .map(|e| scope(&e.name, &e.records, &e.enums))
            .chain([scope("", &program.records, &program.enums)])
            .collect();
        Self {
            entity_enums,
            type_scopes: std::sync::Arc::new(type_scopes),
            checked_options: Default::default(),
            deterministic,
            allow_constructor_payable,
            upgrades: crate::project::UpgradePlan::default(),
            pure_fn_exists_params,
            pure_fn_inner_exists_params,
            pure_fn_keys_params,
            program_enums,
            program_records,
            enum_decls,
            record_decls,
            solidity_import_entities,
            members_with_exists,
            hashmap_iterated_members,
            inner_exists_members,
            test_harness: false,
            entity_const_names,
        }
    }

    pub fn entity_has_const(&self, entity: &str, const_name: &str) -> bool {
        self.entity_const_names
            .get(entity)
            .is_some_and(|names| names.contains(const_name))
    }

    /// Whether `member` of `entity` carries an `_exists` sidecar mapping.
    /// The single source of truth for the declaration and for the
    /// insert/update/remove lowering that has to keep the flag in sync.
    pub fn member_has_exists_sidecar(&self, entity: &str, member: &str) -> bool {
        self.members_with_exists
            .get(entity)
            .is_some_and(|s| s.contains(member))
    }

    /// `<m>_inner_exists` is declared, kept in step and read.
    pub fn member_has_inner_exists(&self, entity: &Entity, member: &str) -> bool {
        crate::codegen::solidity::evm::analysis::member_inner_uses_exists(entity, member)
            || self.inner_exists_members.contains(&format!("{}::{}", entity.name, member))
    }

    pub fn hashmap_member_is_iterated(&self, entity: &Entity, member_name: &str) -> bool {
        self.hashmap_iterated_members
            .contains(&format!("{}::{}", entity.name, member_name))
    }

    pub fn is_deterministic_mode(&self) -> bool {
        self.deterministic
    }

    pub fn lookup_pure_fn_exists_params(
        &self,
        name: &str,
        lib: Option<&str>,
    ) -> Option<Vec<(usize, String)>> {
        self.pure_fn_exists_params
            .get(&pure_fn_sidecar_key(lib, name))
            .cloned()
    }

    pub fn lookup_pure_fn_inner_exists_params(
        &self,
        name: &str,
        lib: Option<&str>,
    ) -> Option<Vec<(usize, String)>> {
        self.pure_fn_inner_exists_params
            .get(&pure_fn_sidecar_key(lib, name))
            .cloned()
    }

    pub fn lookup_pure_fn_keys_params(
        &self,
        name: &str,
        lib: Option<&str>,
    ) -> Option<Vec<(usize, String)>> {
        self.pure_fn_keys_params
            .get(&pure_fn_sidecar_key(lib, name))
            .cloned()
    }

    pub fn is_program_enum(&self, name: &str) -> bool {
        self.program_enums.contains(name)
    }

    pub fn is_program_record(&self, name: &str) -> bool {
        self.program_records.contains(name)
    }

    pub fn lookup_enum(&self, name: &str) -> Option<EnumDecl> {
        self.enum_decls.get(name).cloned()
    }

    /// The declaration a checked nominal type names.
    pub fn enum_of(&self, id: &crate::ir::ty::NominalTypeId) -> Option<EnumDecl> {
        match &id.scope {
            crate::ir::ty::DeclarationScope::Entity(e) => {
                self.entity_enums.get(&(e.clone(), id.name.clone())).cloned()
            }
            _ => self.lookup_enum(&id.name),
        }
    }

    /// The records and enums `entity` declares.
    pub fn entity_types(&self, entity: &str) -> Option<&Entity> {
        self.type_scopes.get(entity)
    }

    /// The records and enums the program declares.
    pub fn program_types(&self) -> &Entity {
        &self.type_scopes[""]
    }

    pub fn lookup_record(&self, name: &str) -> Option<&Record> {
        self.record_decls.get(name)
    }

    pub fn interface_cast_name(&self, entity_name: &str) -> String {
        if self.solidity_import_entities.contains(entity_name) {
            entity_name.to_string()
        } else {
            format!("I{}", entity_name)
        }
    }

    pub fn is_payload_enum_named(&self, name: &str) -> bool {
        self.lookup_enum(name)
            .map(|d| is_payload_enum(&d))
            .unwrap_or(false)
    }
}

pub(crate) fn set_active_ctx(ctx: EvmCtx) {
    ACTIVE_CTX.with(|c| *c.borrow_mut() = Some(ctx));
}

pub(crate) fn reset_active_ctx() {
    ACTIVE_CTX.with(|c| *c.borrow_mut() = None);
}

/// The upgrade policy of `entity` in the active test-codegen context (none
/// when no context is set).
pub(crate) fn active_upgrade_policy(entity: &str) -> Option<crate::project::UpgradePolicy> {
    ACTIVE_CTX.with(|c| c.borrow().as_ref().and_then(|ctx| ctx.upgrade_policy(entity)))
}

pub(crate) fn active_ctx() -> EvmCtx {
    ACTIVE_CTX.with(|c| {
        c.borrow()
            .clone()
            .expect("EvmCtx not set — call set_active_ctx before test codegen")
    })
}

/// A specification expression in a test contract: printed from the checked
/// IR through the harness frame (P11b-6e-3). Validation refuses (X01 / Y) every
/// position the frame cannot print, so there is no other printer.
#[track_caller]
pub(crate) fn gen_expr_test(expr: &Expr, _entity: &Entity) -> Option<String> {
    Some(crate::codegen::evm_test_codegen::spec_print(expr))
}

fn param_uses_exists(body: &Expr, name: &str) -> bool {
    match &body.kind {
        ExprKind::MethodCall(base, method, args) if method == "exists" => {
            if matches!(&base.as_ref().kind, ExprKind::Ident(n) if n == name) {
                return true;
            }
            param_uses_exists(base, name) || args.iter().any(|a| param_uses_exists(a, name))
        }
        ExprKind::MethodCall(base, _, args) => {
            param_uses_exists(base, name) || args.iter().any(|a| param_uses_exists(a, name))
        }
        ExprKind::BinOp(l, _, r) => param_uses_exists(l, name) || param_uses_exists(r, name),
        ExprKind::UnaryOp(_, x) => param_uses_exists(x, name),
        ExprKind::FieldAccess(b, _) => param_uses_exists(b, name),
        ExprKind::Index(b, k) => param_uses_exists(b, name) || param_uses_exists(k, name),
        ExprKind::If(c, t, e) => {
            param_uses_exists(c, name)
                || param_uses_exists(t, name)
                || e.as_ref().map_or(false, |x| param_uses_exists(x, name))
        }
        ExprKind::Let(_, v, b) => param_uses_exists(v, name) || param_uses_exists(b, name),
        ExprKind::Block(items) => items.iter().any(|e| param_uses_exists(e, name)),
        ExprKind::FnCall(_, args) | ExprKind::MacroRef(_, args) => {
            args.iter().any(|a| param_uses_exists(a, name))
        }
        ExprKind::Cast(e, _) => param_uses_exists(e, name),
        ExprKind::Tuple(es) => es.iter().any(|e| param_uses_exists(e, name)),
        ExprKind::Match(s, arms) => {
            param_uses_exists(s, name) || arms.iter().any(|a| param_uses_exists(&a.body, name))
        }
        ExprKind::Some(e) => param_uses_exists(e, name),
        ExprKind::Range(s, e) => param_uses_exists(s, name) || param_uses_exists(e, name),
        _ => false,
    }
}

/// Map parameters whose caller passes the `_exists` companion (first) and the
/// `_inner_exists` companion of a two-level map (second): the body reads
/// `p.exists(k)` / `p[k].exists(j)`, or hands `p` / `p[k]` to a parameter
/// that needs one. Keyed by `pure_fn_sidecar_key`.
type SidecarParams = HashMap<String, Vec<(usize, String)>>;

fn build_pure_fn_exists_params(program: &Program) -> (SidecarParams, SidecarParams) {
    fn direct_inner(e: &Expr, name: &str) -> bool {
        if let ExprKind::MethodCall(base, m, _) = &e.kind {
            if (m == "exists" || m == "contains")
                && matches!(&base.kind, ExprKind::Index(b, _) if matches!(&b.kind, ExprKind::Ident(n) if n == name))
            {
                return true;
            }
        }
        let mut found = false;
        crate::validate::walk_subexprs(e, &mut |c| found |= direct_inner(c, name));
        found
    }
    /// `(callee keys, position, map name, is a row)` of every pure-fn call
    /// argument in `e` that is a map name `p` or a row `p[k]`.
    fn calls(e: &Expr, lib: Option<&str>, out: &mut Vec<(Vec<String>, usize, String, bool)>) {
        let keys = match &e.kind {
            ExprKind::FnCall(name, _) => {
                let mut k = vec![pure_fn_sidecar_key(lib, name)];
                if lib.is_some() {
                    k.push(name.clone());
                }
                Some(k)
            }
            ExprKind::EnumVariantWithData(l, name, _) => Some(vec![pure_fn_sidecar_key(Some(l), name)]),
            _ => None,
        };
        if let (Some(keys), ExprKind::FnCall(_, args) | ExprKind::EnumVariantWithData(_, _, args)) = (keys, &e.kind) {
            for (i, a) in args.iter().enumerate() {
                match &a.kind {
                    ExprKind::Ident(n) => out.push((keys.clone(), i, n.clone(), false)),
                    ExprKind::Index(b, _) => {
                        if let ExprKind::Ident(n) = &b.kind {
                            out.push((keys.clone(), i, n.clone(), true));
                        }
                    }
                    _ => {}
                }
            }
        }
        crate::validate::walk_subexprs(e, &mut |c| calls(c, lib, out));
    }
    let needs = |m: &SidecarParams, keys: &[String], i: usize| {
        keys.iter().any(|k| m.get(k).is_some_and(|hits| hits.iter().any(|(j, _)| *j == i)))
    };
    let entries: Vec<(Option<&str>, &PureFn)> = program
        .pure_fns
        .iter()
        .map(|pf| (None, pf))
        .chain(
            program
                .libraries
                .iter()
                .flat_map(|lib| lib.pure_fns.iter().map(move |pf| (Some(lib.name.as_str()), pf))),
        )
        .collect();
    let mut exists = SidecarParams::new();
    let mut inner = SidecarParams::new();
    let mut changed = true;
    while changed {
        changed = false;
        for (lib, pf) in &entries {
            let key = pure_fn_sidecar_key(*lib, &pf.name);
            let mut sites = Vec::new();
            calls(&pf.body, *lib, &mut sites);
            for (i, p) in pf.params.iter().enumerate() {
                if !is_mapping_type(&p.ty) {
                    continue;
                }
                let nested = matches!(&p.ty, Type::Generic(_, ps) if ps.len() == 2 && is_mapping_type(&ps[1]));
                let has = |m: &SidecarParams| m.get(&key).is_some_and(|h| h.iter().any(|(j, _)| *j == i));
                if !has(&exists)
                    && (param_uses_exists(&pf.body, &p.name)
                        || sites.iter().any(|(k, j, n, row)| !row && *n == p.name && needs(&exists, k, *j)))
                {
                    exists.entry(key.clone()).or_default().push((i, p.name.clone()));
                    changed = true;
                }
                if nested
                    && !has(&inner)
                    && (direct_inner(&pf.body, &p.name)
                        || sites.iter().any(|(k, j, n, row)| {
                            *n == p.name && needs(if *row { &exists } else { &inner }, k, *j)
                        }))
                {
                    inner.entry(key.clone()).or_default().push((i, p.name.clone()));
                    changed = true;
                }
            }
        }
    }
    for hits in exists.values_mut().chain(inner.values_mut()) {
        hits.sort();
    }
    (exists, inner)
}

fn param_uses_iteration(body: &Expr, name: &str) -> bool {
    fn is_iter_method(method: &str) -> bool {
        matches!(method, "keys" | "values" | "iter")
    }
    fn is_chain_method(method: &str) -> bool {
        matches!(
            method,
            "fold" | "collect" | "filter" | "map" | "take" | "enumerate"
        )
    }
    fn walk(expr: &Expr, param_name: &str) -> bool {
        match &expr.kind {
            ExprKind::MethodCall(base, method, args) => {
                if matches!(method.as_str(), "is_empty" | "len") && args.is_empty() {
                    if let ExprKind::Ident(n) = &base.as_ref().kind {
                        if n == param_name {
                            return true;
                        }
                    }
                }
                if (is_iter_method(method) && args.is_empty()) || is_chain_method(method) {
                    if let ExprKind::Ident(n) = &base.as_ref().kind {
                        if n == param_name {
                            return true;
                        }
                    }
                }
                walk(base, param_name) || args.iter().any(|a| walk(a, param_name))
            }
            ExprKind::For(_, it, body) => {
                matches!(&it.as_ref().kind, ExprKind::Ident(n) if n == param_name)
                    || walk(it, param_name)
                    || walk(body, param_name)
            }
            ExprKind::BinOp(l, _, r) => walk(l, param_name) || walk(r, param_name),
            ExprKind::UnaryOp(_, e) => walk(e, param_name),
            ExprKind::FieldAccess(b, _) => walk(b, param_name),
            ExprKind::Index(b, k) => walk(b, param_name) || walk(k, param_name),
            ExprKind::FnCall(_, args) | ExprKind::MacroRef(_, args) => {
                args.iter().any(|a| walk(a, param_name))
            }
            ExprKind::If(c, t, e) => {
                walk(c, param_name)
                    || walk(t, param_name)
                    || e.as_ref().map_or(false, |x| walk(x, param_name))
            }
            ExprKind::Let(_, v, b) => walk(v, param_name) || walk(b, param_name),
            ExprKind::Block(items) => items.iter().any(|e| walk(e, param_name)),
            ExprKind::RecordConstruct(_, fields) => {
                fields.iter().any(|(_, e)| walk(e, param_name))
            }
            ExprKind::RecordUpdate(b, fields) => {
                walk(b, param_name) || fields.iter().any(|(_, e)| walk(e, param_name))
            }
            ExprKind::Closure(_, b) => walk(b, param_name),
            ExprKind::Cast(e, _) => walk(e, param_name),
            ExprKind::Tuple(es) => es.iter().any(|e| walk(e, param_name)),
            ExprKind::Match(s, arms) => {
                walk(s, param_name) || arms.iter().any(|a| walk(&a.body, param_name))
            }
            ExprKind::EnumVariantWithData(_, _, args) => args.iter().any(|a| walk(a, param_name)),
            ExprKind::Some(e) => walk(e, param_name),
            ExprKind::Range(s, e) => walk(s, param_name) || walk(e, param_name),
            ExprKind::NamespacedCall { args, .. } => args.iter().any(|a| walk(a, param_name)),
            ExprKind::AddressOf {
                args, with_params, ..
            } => {
                args.iter().any(|a| walk(a, param_name))
                    || with_params.iter().any(|(_, e)| walk(e, param_name))
            }
            ExprKind::Encode { value, .. } => walk(value, param_name),
            _ => false,
        }
    }
    walk(body, name)
}

fn collect_pure_fn_keys_params_direct(pf: &PureFn) -> Vec<(usize, String)> {
    let mut hits = Vec::new();
    for (i, p) in pf.params.iter().enumerate() {
        if is_mapping_type(&p.ty) && param_uses_iteration(&pf.body, &p.name) {
            hits.push((i, p.name.clone()));
        }
    }
    hits
}

fn param_passes_to_keys_callee(
    body: &Expr,
    param_name: &str,
    keys_map: &HashMap<String, Vec<(usize, String)>>,
    lib: Option<&str>,
) -> bool {
    fn walk(
        expr: &Expr,
        param_name: &str,
        keys_map: &HashMap<String, Vec<(usize, String)>>,
        lib: Option<&str>,
    ) -> bool {
        match &expr.kind {
            ExprKind::FnCall(name, args) => {
                for (i, arg) in args.iter().enumerate() {
                    if matches!(&arg.kind, ExprKind::Ident(n) if n == param_name) {
                        let qualified = pure_fn_sidecar_key(lib, name);
                        if keys_map
                            .get(&qualified)
                            .map_or(false, |hits| hits.iter().any(|(idx, _)| *idx == i))
                        {
                            return true;
                        }
                        if lib.is_some()
                            && keys_map
                                .get(name)
                                .map_or(false, |hits| hits.iter().any(|(idx, _)| *idx == i))
                        {
                            return true;
                        }
                    }
                }
                args.iter().any(|a| walk(a, param_name, keys_map, lib))
            }
            ExprKind::BinOp(l, _, r) => {
                walk(l, param_name, keys_map, lib) || walk(r, param_name, keys_map, lib)
            }
            ExprKind::UnaryOp(_, e) => walk(e, param_name, keys_map, lib),
            ExprKind::FieldAccess(b, _) => walk(b, param_name, keys_map, lib),
            ExprKind::Index(b, k) => walk(b, param_name, keys_map, lib) || walk(k, param_name, keys_map, lib),
            ExprKind::If(c, t, e) => {
                walk(c, param_name, keys_map, lib)
                    || walk(t, param_name, keys_map, lib)
                    || e.as_ref().map_or(false, |x| walk(x, param_name, keys_map, lib))
            }
            ExprKind::Let(_, v, b) => walk(v, param_name, keys_map, lib) || walk(b, param_name, keys_map, lib),
            ExprKind::Block(items) => items.iter().any(|e| walk(e, param_name, keys_map, lib)),
            ExprKind::MethodCall(b, _, args) => {
                walk(b, param_name, keys_map, lib)
                    || args.iter().any(|a| walk(a, param_name, keys_map, lib))
            }
            ExprKind::MacroRef(_, args) | ExprKind::Tuple(args) => {
                args.iter().any(|a| walk(a, param_name, keys_map, lib))
            }
            ExprKind::RecordConstruct(_, fields) | ExprKind::RecordUpdate(_, fields) => fields
                .iter()
                .any(|(_, e)| walk(e, param_name, keys_map, lib)),
            ExprKind::Match(s, arms) => {
                walk(s, param_name, keys_map, lib)
                    || arms.iter().any(|a| walk(&a.body, param_name, keys_map, lib))
            }
            ExprKind::Closure(_, b) => walk(b, param_name, keys_map, lib),
            ExprKind::Cast(e, _) | ExprKind::Some(e) => walk(e, param_name, keys_map, lib),
            ExprKind::For(_, it, b) => {
                walk(it, param_name, keys_map, lib) || walk(b, param_name, keys_map, lib)
            }
            ExprKind::EnumVariantWithData(_, _, args) => {
                args.iter().any(|a| walk(a, param_name, keys_map, lib))
            }
            ExprKind::Range(s, e) => walk(s, param_name, keys_map, lib) || walk(e, param_name, keys_map, lib),
            ExprKind::NamespacedCall { args, .. } => args.iter().any(|a| walk(a, param_name, keys_map, lib)),
            ExprKind::AddressOf {
                args, with_params, ..
            } => {
                args.iter().any(|a| walk(a, param_name, keys_map, lib))
                    || with_params
                        .iter()
                        .any(|(_, e)| walk(e, param_name, keys_map, lib))
            }
            ExprKind::Encode { value, .. } => walk(value, param_name, keys_map, lib),
            _ => false,
        }
    }
    walk(body, param_name, keys_map, lib)
}

fn build_pure_fn_keys_params(program: &Program) -> HashMap<String, Vec<(usize, String)>> {
    let entries: Vec<(Option<String>, &PureFn)> = program
        .pure_fns
        .iter()
        .map(|pf| (None, pf))
        .chain(
            program
                .libraries
                .iter()
                .flat_map(|lib| lib.pure_fns.iter().map(|pf| (Some(lib.name.clone()), pf))),
        )
        .collect();

    let mut m = HashMap::new();
    for (lib, pf) in &entries {
        let hits = collect_pure_fn_keys_params_direct(pf);
        if !hits.is_empty() {
            m.insert(pure_fn_sidecar_key(lib.as_deref(), &pf.name), hits);
        }
    }

    let mut changed = true;
    while changed {
        changed = false;
        for (lib, pf) in &entries {
            let key = pure_fn_sidecar_key(lib.as_deref(), &pf.name);
            let mut hits = m.get(&key).cloned().unwrap_or_default();
            for (i, p) in pf.params.iter().enumerate() {
                if !is_mapping_type(&p.ty) || hits.iter().any(|(idx, _)| *idx == i) {
                    continue;
                }
                if param_uses_iteration(&pf.body, &p.name)
                    || param_passes_to_keys_callee(&pf.body, &p.name, &m, lib.as_deref())
                {
                    hits.push((i, p.name.clone()));
                    changed = true;
                }
            }
            if !hits.is_empty() {
                m.insert(key, hits);
            }
        }
    }
    m
}

fn pure_fn_sidecar_key(lib: Option<&str>, fn_name: &str) -> String {
    match lib {
        Some(l) => format!("{}::{}", l, fn_name),
        None => fn_name.to_string(),
    }
}
