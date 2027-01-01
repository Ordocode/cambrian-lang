// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! Solidity-compatible storage layout computation for entity members.
//!
//! Solidity assigns storage slots sequentially to non-immutable state
//! variables starting from slot 0. Consecutive value types that fit in
//! 32 bytes are packed into the same slot (lower-order bytes first).
//! Each `mapping(K => V)` and dynamic array occupies a full slot index,
//! but the actual data lives at a hash-derived location:
//!
//! * `mapping(K => V)` value at key `k` lives at `keccak256(abi.encode(k, slot))`.
//! * Dynamic array: length at `slot`, elements starting at `keccak256(slot)`.
//! * Struct / record members always start a fresh slot; fields pack
//!   internally with the same rules, then the next state variable resumes
//!   at the next unused slot (PM-024 / solc storage-layout).
//!
//! This module mirrors the layout produced by [`crate::codegen::evm`]:
//!
//! * Identity members → declared as `immutable` (not stored, no slot).
//! * `_factory` (deterministic mode) → `immutable` (no slot).
//! * Each non-identity member → packed into slots in declaration order.
//! * `mapping`s annotated with `.exists()` use → an additional `_exists`
//!   shadow mapping slot, immediately after the parent mapping slot.
//! * `_initialized: bool` (deterministic + non-identity init params) →
//!   packed at the end like any other value type.
//!
//! An upgradeable entity's proxy storage ([`compute_layout_upgradeable`])
//! differs: `_factory` and the identity members are storage variables, and
//! `_initialized` is always present.

use super::solidity::{has_non_identity_init_params, is_mapping_type, transforms_use_exists};
use crate::ast::{Entity, EnumDecl, Program, Record, Type};

/// What kind of storage slot a member occupies.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SlotKind {
    /// Value type — slot holds the value (possibly packed with neighbors).
    Value,
    /// `mapping(K => V)` — slot itself is unused; value at `keccak(key . slot)`.
    Mapping,
    /// Dynamic array — slot holds length; data at `keccak(slot) + index`.
    DynamicArray,
    /// Struct / record — occupies one or more exclusive slots (fields pack
    /// internally); `slot` is the starting slot index.
    Struct,
}

#[derive(Debug, Clone)]
pub struct SlotInfo {
    pub name: String,
    pub ty: Option<Type>,
    pub slot: u64,
    /// Byte offset within the slot (0 = lowest-order bytes). Only meaningful
    /// for [`SlotKind::Value`]; mappings / arrays / structs always use offset 0.
    pub offset: u8,
    /// Byte size of the value within the slot. Mappings / arrays report 32.
    /// Structs report total packed byte width across their slots.
    pub size: u32,
    pub kind: SlotKind,
}

impl SlotInfo {
    /// True when this member alone occupies its storage slot (safe for a full-word
    /// `vm.store` without clobbering neighbors).
    pub fn occupies_full_slot(&self) -> bool {
        self.size == 32 || matches!(self.kind, SlotKind::Struct)
    }
}

#[derive(Debug, Clone, Default)]
pub struct StorageLayout {
    pub slots: Vec<SlotInfo>,
}

impl StorageLayout {
    pub fn lookup(&self, name: &str) -> Option<&SlotInfo> {
        self.slots.iter().find(|s| s.name == name)
    }

    /// True when `info` is the only occupant of its storage slot, so a
    /// full-word `vm.store` cannot clobber a neighbor. A lone `uint64` at
    /// offset 0 (with the high bytes unused) qualifies — Solidity reads
    /// only the low `size` bytes.
    pub fn is_exclusive(&self, info: &SlotInfo) -> bool {
        info.occupies_full_slot()
            || matches!(info.kind, SlotKind::Struct)
            || self.slots.iter().filter(|s| s.slot == info.slot).count() == 1
    }
}

/// Compute the slot layout for an entity (entity-local records / enums only).
pub fn compute_layout(entity: &Entity, deterministic: bool) -> StorageLayout {
    compute_layout_with_records(entity, deterministic, &[], &[])
}

/// Like [`compute_layout`], but also resolves program-scope `record` / `enum` names.
pub fn compute_layout_with_program(
    entity: &Entity,
    deterministic: bool,
    program: &Program,
) -> StorageLayout {
    // A map member's sidecars are the ones the contract declares (EVM-13):
    // `_exists`, `_inner_exists`, and `_keys` / `_keys_index` when iterated.
    let ctx = super::solidity::EvmCtx::build(program, true, true);
    let sidecars = |member: &str| MapSidecars {
        exists: ctx.member_has_exists_sidecar(&entity.name, member),
        inner_exists: ctx.member_has_inner_exists(entity, member),
        keys: ctx.hashmap_member_is_iterated(entity, member),
    };
    layout(entity, deterministic, false, &program.records, &program.enums, Some(&sidecars))
}

/// The layout of an upgradeable entity (proxy storage): `_factory` and the
/// identity members are storage variables there, not immutables, ahead of
/// the other members in declaration order; `_initialized` always follows.
pub fn compute_layout_upgradeable(entity: &Entity, program: &Program) -> StorageLayout {
    let ctx = super::solidity::EvmCtx::build(program, true, true);
    let sidecars = |member: &str| MapSidecars {
        exists: ctx.member_has_exists_sidecar(&entity.name, member),
        inner_exists: ctx.member_has_inner_exists(entity, member),
        keys: ctx.hashmap_member_is_iterated(entity, member),
    };
    layout(entity, true, true, &program.records, &program.enums, Some(&sidecars))
}

/// The storage variables the contract declares after a map member.
pub struct MapSidecars {
    pub exists: bool,
    pub inner_exists: bool,
    /// `<m>_keys` (dynamic array) and `<m>_keys_index` (mapping).
    pub keys: bool,
}

/// Compute the slot layout, looking up record / enum definitions in
/// `entity` then `program_records` / `program_enums` (PM-024 / PW3-O-003).
/// Without the program the only map sidecar known is `_exists` from a
/// transform's `.exists()`; [`compute_layout_with_program`] knows them all.
pub fn compute_layout_with_records(
    entity: &Entity,
    deterministic: bool,
    program_records: &[Record],
    program_enums: &[EnumDecl],
) -> StorageLayout {
    layout(entity, deterministic, false, program_records, program_enums, None)
}

fn layout(
    entity: &Entity,
    deterministic: bool,
    upgradeable: bool,
    program_records: &[Record],
    program_enums: &[EnumDecl],
    sidecars: Option<&dyn Fn(&str) -> MapSidecars>,
) -> StorageLayout {
    let mut slots = Vec::new();
    let mut next_slot: u64 = 0;
    let mut used_in_slot: u8 = 0;
    let scope = TypeScope { own: Some(entity), records: program_records, enums: program_enums };

    // _factory immutable in deterministic mode — no slot; storage when upgradeable.
    let _ = deterministic;
    if upgradeable {
        slots.push(SlotInfo {
            name: "_factory".to_string(),
            ty: Some(Type::Simple("address".into())),
            slot: 0,
            offset: 0,
            size: 20,
            kind: SlotKind::Value,
        });
        used_in_slot = 20;
    }

    for m in &entity.members {
        if m.is_identity && !upgradeable {
            // immutable — no storage slot
            continue;
        }

        if let Some((fields, tag, inner)) = scope.struct_fields(&m.ty) {
            // Solidity structs always start a fresh slot and never pack
            // with neighboring state variables; fields pack internally.
            if used_in_slot > 0 {
                next_slot += 1;
            }
            let start = next_slot;
            let (end_slot, end_used, total_size) = pack_fields(&fields, tag, inner, next_slot);
            // After a struct, the next state variable starts at the next
            // unused slot (solc never continues packing into a partial
            // trailing struct slot from outside the struct).
            next_slot = if end_used > 0 { end_slot + 1 } else { end_slot };
            used_in_slot = 0;
            slots.push(SlotInfo {
                name: m.name.clone(),
                ty: Some(m.ty.clone()),
                slot: start,
                offset: 0,
                size: total_size,
                kind: SlotKind::Struct,
            });
            continue;
        }

        let kind = if is_mapping_type(&m.ty) {
            SlotKind::Mapping
        } else if is_dynamic_array(&m.ty) {
            SlotKind::DynamicArray
        } else {
            SlotKind::Value
        };

        let (slot, offset, size) = match kind {
            SlotKind::Mapping | SlotKind::DynamicArray => {
                // Mappings / dynamic arrays always start a fresh slot and
                // consume it entirely (data lives at a keccak-derived address).
                if used_in_slot > 0 {
                    next_slot += 1;
                }
                let s = next_slot;
                next_slot += 1;
                used_in_slot = 0;
                (s, 0u8, 32u8)
            }
            SlotKind::Value => {
                let size = scope.value_nbytes(&m.ty);
                if used_in_slot > 0 && used_in_slot + size > 32 {
                    next_slot += 1;
                    used_in_slot = 0;
                }
                let s = next_slot;
                let offset = used_in_slot;
                used_in_slot += size;
                if used_in_slot == 32 {
                    next_slot += 1;
                    used_in_slot = 0;
                }
                (s, offset, size)
            }
            SlotKind::Struct => unreachable!("handled above"),
        };

        let kind_for_check = kind.clone();
        slots.push(SlotInfo {
            name: m.name.clone(),
            ty: Some(m.ty.clone()),
            slot,
            offset,
            size: u32::from(size),
            kind,
        });

        if matches!(kind_for_check, SlotKind::Mapping) {
            let side = match sidecars {
                Some(f) => f(&m.name),
                None => MapSidecars {
                    exists: transforms_use_exists(&entity.members, &m.name),
                    inner_exists: false,
                    keys: false,
                },
            };
            // Each sidecar occupies its own full slot, in declaration order.
            let mut push = |name: String, kind: SlotKind| {
                if used_in_slot > 0 {
                    next_slot += 1;
                }
                slots.push(SlotInfo { name, ty: None, slot: next_slot, offset: 0, size: 32, kind });
                next_slot += 1;
                used_in_slot = 0;
            };
            if side.exists {
                push(format!("{}_exists", m.name), SlotKind::Mapping);
            }
            if side.inner_exists {
                push(format!("{}_inner_exists", m.name), SlotKind::Mapping);
            }
            if side.keys {
                push(format!("{}_keys", m.name), SlotKind::DynamicArray);
                push(format!("{}_keys_index", m.name), SlotKind::Mapping);
            }
        }
    }

    if upgradeable || (deterministic && has_non_identity_init_params(entity)) {
        // `_initialized: bool` packs like any other 1-byte value.
        let size = 1u8;
        if used_in_slot > 0 && used_in_slot + size > 32 {
            next_slot += 1;
            used_in_slot = 0;
        }
        let offset = used_in_slot;
        slots.push(SlotInfo {
            name: "_initialized".to_string(),
            ty: Some(Type::Simple("bool".into())),
            slot: next_slot,
            offset,
            size: u32::from(size),
            kind: SlotKind::Value,
        });
    }

    StorageLayout { slots }
}

/// The records and enums a type name can mean: the entity's own first, then
/// the program's.
#[derive(Clone, Copy)]
pub(crate) struct TypeScope<'a> {
    pub own: Option<&'a Entity>,
    pub records: &'a [Record],
    pub enums: &'a [EnumDecl],
}

impl<'a> TypeScope<'a> {
    fn declares(&self, name: &str) -> bool {
        self.own.is_some_and(|e| e.records.iter().any(|r| r.name == name) || e.enums.iter().any(|x| x.name == name))
    }

    /// The scope `name`'s declaration names its own fields in: an entity's
    /// type of the same name does not reach into a program type.
    fn of(self, name: &str) -> TypeScope<'a> {
        if self.declares(name) {
            self
        } else {
            TypeScope { own: None, ..self }
        }
    }

    pub(crate) fn record(self, ty: &Type) -> Option<(&'a Record, TypeScope<'a>)> {
        let Type::Simple(name) = ty else { return None };
        let scope = self.of(name);
        let records = scope.own.map_or(scope.records, |e| &e.records);
        Some((records.iter().find(|r| r.name == *name)?, scope))
    }

    pub(crate) fn enumeration(self, ty: &Type) -> Option<(&'a EnumDecl, TypeScope<'a>)> {
        let Type::Simple(name) = ty else { return None };
        let scope = self.of(name);
        let enums = scope.own.map_or(scope.enums, |e| &e.enums);
        Some((enums.iter().find(|e| e.name == *name)?, scope))
    }

    /// The fields of the Solidity struct `ty` is stored as, with the bytes
    /// ahead of them (the tag of a payload enum or an `Option`).
    fn struct_fields(self, ty: &Type) -> Option<(Vec<Type>, u8, TypeScope<'a>)> {
        if let Type::Generic(g, ps) = ty {
            return (g == "Option" && ps.len() == 1).then(|| (ps.clone(), 1, self));
        }
        if let Some((rec, scope)) = self.record(ty) {
            return Some((rec.fields.iter().map(|f| f.ty.clone()).collect(), 0, scope));
        }
        let (decl, scope) = self.enumeration(ty)?;
        let fields: Vec<Type> = decl.variants.iter().flat_map(|v| v.fields.clone()).collect();
        (!fields.is_empty()).then_some((fields, 1, scope))
    }

    /// Bytes of a value that is not stored as a struct.
    fn value_nbytes(self, ty: &Type) -> u8 {
        if self.enumeration(ty).is_some() {
            // A unit enum: Solidity's `enum` is a uint8.
            return 1;
        }
        sol_value_nbytes(ty).unwrap_or(32)
    }
}

/// Pack `fields` starting at `start_slot`, of which `used_in_slot` bytes are
/// taken. Returns `(next_slot_index, used_in_last_slot, total_bytes)`.
fn pack_fields(fields: &[Type], used: u8, scope: TypeScope<'_>, start_slot: u64) -> (u64, u8, u32) {
    let mut next_slot = start_slot;
    let mut used_in_slot = used;
    let mut total_bytes = u32::from(used);

    for ty in fields {
        if let Some((nested, tag, inner)) = scope.struct_fields(ty) {
            if used_in_slot > 0 {
                next_slot += 1;
            }
            let (end_slot, end_used, nested_bytes) = pack_fields(&nested, tag, inner, next_slot);
            total_bytes += nested_bytes;
            next_slot = if end_used > 0 { end_slot + 1 } else { end_slot };
            used_in_slot = 0;
            continue;
        }

        // A mapping or dynamic array fills a slot of its own.
        let size = scope.value_nbytes(ty);
        if used_in_slot > 0 && used_in_slot + size > 32 {
            next_slot += 1;
            used_in_slot = 0;
        }
        used_in_slot += size;
        total_bytes += u32::from(size);
        if used_in_slot == 32 {
            next_slot += 1;
            used_in_slot = 0;
        }
    }

    (next_slot, used_in_slot, total_bytes)
}

/// Byte width of a Solidity value type for storage packing. Returns `None`
/// for types that always consume a full slot (mappings, dynamic arrays,
/// references) — callers should treat those as 32-byte exclusive slots.
pub fn sol_value_nbytes(ty: &Type) -> Option<u8> {
    match ty {
        Type::Simple(name) => match name.as_str() {
            "bool" => Some(1),
            "u8" | "i8" | "uint8" | "int8" | "bytes1" => Some(1),
            "u16" | "i16" | "uint16" | "int16" | "bytes2" => Some(2),
            "u32" | "i32" | "uint32" | "int32" | "bytes4" => Some(4),
            "u64" | "i64" | "uint64" | "int64" | "bytes8" => Some(8),
            "u128" | "i128" | "uint128" | "int128" | "bytes16" => Some(16),
            "u256" | "U256" | "uint256" | "int256" | "bytes32" | "pubkey" => Some(32),
            "address" => Some(20),
            // CamData / String / bytes are dynamic — full slot for the pointer.
            "CamData" | "String" | "string" | "bytes" => Some(32),
            // Unknown names (including unresolved records when no table is
            // passed) fall back to one word — prefer `compute_layout_with_*`.
            _ => Some(32),
        },
        Type::TypedAddress(_) => Some(20),
        Type::Generic(name, _)
            if name == "HashMap" || name == "Vec" || name == "array" || name == "Option" =>
        {
            // Option<T> is a tagged-union struct (tag + payload) and
            // occupies its own storage slot(s); solc will not pack it
            // with a following value type.
            if name == "Option" {
                Some(32)
            } else {
                None
            }
        }
        Type::Tuple(_) => Some(32),
        _ => Some(32),
    }
}

fn is_dynamic_array(ty: &Type) -> bool {
    matches!(ty, Type::Generic(name, _) if name == "Vec" || name == "array")
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::{EnumDecl, EnumVariant, Field, Member, Span};

    fn mk_member(name: &str, ty: Type, is_id: bool) -> Member {
        Member {
            name: name.to_string(),
            ty,
            is_identity: is_id,
            default_value: None,
            transforms: vec![],
            span: Span::none(),
        }
    }

    fn mk_entity(members: Vec<Member>) -> Entity {
        Entity {
            name: "T".to_string(),
            records: vec![],
            enums: vec![],
            type_aliases: vec![],
            constants: vec![],
            macros: vec![],
            routes: vec![],
            members,
            events: vec![],
            errors: vec![],
            span: Span::none(),
        }
    }

    #[test]
    fn sequential_value_slots() {
        let e = mk_entity(vec![
            mk_member("a", Type::Simple("U256".into()), false),
            mk_member("b", Type::Simple("U256".into()), false),
            mk_member("c", Type::Simple("bool".into()), false),
        ]);
        let l = compute_layout(&e, false);
        assert_eq!(l.slots.len(), 3);
        assert_eq!(l.slots[0].slot, 0);
        assert_eq!(l.slots[1].slot, 1);
        // bool packs into its own slot (slot 2) because prior members are full words.
        assert_eq!(l.slots[2].slot, 2);
        assert!(matches!(l.slots[0].kind, SlotKind::Value));
    }

    #[test]
    fn packs_address_and_uint64() {
        // Mirrors Governor: address + address + address + u64 + U256 + u64.
        let e = mk_entity(vec![
            mk_member("m_token", Type::Simple("address".into()), false),
            mk_member("m_timelock", Type::Simple("address".into()), false),
            mk_member("m_admin", Type::Simple("address".into()), false),
            mk_member("m_voting_period", Type::Simple("u64".into()), false),
            mk_member("m_quorum", Type::Simple("U256".into()), false),
            mk_member("m_min_delay", Type::Simple("u64".into()), false),
        ]);
        let l = compute_layout(&e, false);
        assert_eq!(l.lookup("m_token").unwrap().slot, 0);
        assert_eq!(l.lookup("m_timelock").unwrap().slot, 1);
        // address (20) + u64 (8) = 28 → pack into slot 2.
        assert_eq!(l.lookup("m_admin").unwrap().slot, 2);
        assert_eq!(l.lookup("m_admin").unwrap().offset, 0);
        assert_eq!(l.lookup("m_voting_period").unwrap().slot, 2);
        assert_eq!(l.lookup("m_voting_period").unwrap().offset, 20);
        // U256 needs a full slot → slot 3.
        assert_eq!(l.lookup("m_quorum").unwrap().slot, 3);
        assert!(l.lookup("m_quorum").unwrap().occupies_full_slot());
        // trailing u64 → slot 4.
        assert_eq!(l.lookup("m_min_delay").unwrap().slot, 4);
    }

    #[test]
    fn mapping_slot_marked() {
        let e = mk_entity(vec![
            mk_member("count", Type::Simple("U256".into()), false),
            mk_member(
                "balances",
                Type::Generic(
                    "HashMap".into(),
                    vec![Type::Simple("address".into()), Type::Simple("U256".into())],
                ),
                false,
            ),
        ]);
        let l = compute_layout(&e, false);
        assert!(matches!(l.slots[0].kind, SlotKind::Value));
        assert!(matches!(l.slots[1].kind, SlotKind::Mapping));
        assert_eq!(l.slots[1].slot, 1);
    }

    #[test]
    fn lookup_by_name() {
        let e = mk_entity(vec![
            mk_member("a", Type::Simple("U256".into()), false),
            mk_member("b", Type::Simple("U256".into()), false),
        ]);
        let l = compute_layout(&e, false);
        assert_eq!(l.lookup("b").unwrap().slot, 1);
        assert!(l.lookup("zzz").is_none());
    }

    #[test]
    fn identity_members_skip_slots() {
        let e = mk_entity(vec![
            mk_member("id", Type::Simple("U256".into()), true),
            mk_member("count", Type::Simple("U256".into()), false),
        ]);
        let l = compute_layout(&e, false);
        assert_eq!(l.slots.len(), 1);
        assert_eq!(l.slots[0].name, "count");
        assert_eq!(l.slots[0].slot, 0);
    }

    #[test]
    fn record_member_spans_field_slots() {
        // PM-024: m_a:u64 @0, Info{U256,U256} @1–2, m_b:u64 @3.
        let mut e = mk_entity(vec![
            mk_member("m_a", Type::Simple("u64".into()), false),
            mk_member("m_info", Type::Simple("Info".into()), false),
            mk_member("m_b", Type::Simple("u64".into()), false),
        ]);
        e.records.push(Record {
            name: "Info".into(),
            fields: vec![
                Field {
                    name: "lo".into(),
                    ty: Type::Simple("U256".into()),
                },
                Field {
                    name: "hi".into(),
                    ty: Type::Simple("U256".into()),
                },
            ],
            span: Span::none(),
        });
        let l = compute_layout(&e, false);
        assert_eq!(l.lookup("m_a").unwrap().slot, 0);
        assert_eq!(l.lookup("m_info").unwrap().slot, 1);
        assert!(matches!(l.lookup("m_info").unwrap().kind, SlotKind::Struct));
        assert_eq!(l.lookup("m_b").unwrap().slot, 3);
    }

    fn mk_unit_enum(name: &str, variants: &[&str]) -> EnumDecl {
        EnumDecl {
            name: name.to_string(),
            variants: variants
                .iter()
                .map(|v| EnumVariant {
                    name: v.to_string(),
                    fields: vec![],
                })
                .collect(),
            span: Span::none(),
        }
    }

    #[test]
    fn packs_unit_enum_and_uint64() {
        let mut e = mk_entity(vec![
            mk_member("m_c", Type::Simple("Color".into()), false),
            mk_member("m_x", Type::Simple("u64".into()), false),
        ]);
        e.enums.push(mk_unit_enum("Color", &["Red", "Green"]));
        let l = compute_layout(&e, false);
        let c = l.lookup("m_c").unwrap();
        let x = l.lookup("m_x").unwrap();
        assert_eq!(c.slot, 0);
        assert_eq!(c.offset, 0);
        assert_eq!(c.size, 1);
        assert_eq!(x.slot, 0);
        assert_eq!(x.offset, 1);
        assert_eq!(x.size, 8);
        assert!(!l.is_exclusive(x));
    }

    #[test]
    fn packs_consecutive_unit_enums() {
        let mut e = mk_entity(vec![
            mk_member("m_a", Type::Simple("Color".into()), false),
            mk_member("m_b", Type::Simple("Color".into()), false),
        ]);
        e.enums.push(mk_unit_enum("Color", &["Red", "Green"]));
        let l = compute_layout(&e, false);
        assert_eq!(l.lookup("m_a").unwrap().offset, 0);
        assert_eq!(l.lookup("m_b").unwrap().offset, 1);
        assert_eq!(l.lookup("m_a").unwrap().slot, 0);
        assert_eq!(l.lookup("m_b").unwrap().slot, 0);
    }

    #[test]
    fn packs_bool_and_unit_enum() {
        let mut e = mk_entity(vec![
            mk_member("m_ok", Type::Simple("bool".into()), false),
            mk_member("m_c", Type::Simple("Color".into()), false),
        ]);
        e.enums.push(mk_unit_enum("Color", &["Red", "Green"]));
        let l = compute_layout(&e, false);
        assert_eq!(l.lookup("m_ok").unwrap().offset, 0);
        assert_eq!(l.lookup("m_c").unwrap().offset, 1);
        assert_eq!(l.lookup("m_c").unwrap().slot, 0);
    }

    #[test]
    fn payload_enum_is_struct_exclusive() {
        let mut e = mk_entity(vec![
            mk_member("m_a", Type::Simple("Action".into()), false),
            mk_member("m_x", Type::Simple("u64".into()), false),
        ]);
        e.enums.push(EnumDecl {
            name: "Action".into(),
            variants: vec![
                EnumVariant {
                    name: "Deposit".into(),
                    fields: vec![Type::Simple("U256".into())],
                },
                EnumVariant {
                    name: "Approve".into(),
                    fields: vec![],
                },
            ],
            span: Span::none(),
        });
        let l = compute_layout(&e, false);
        assert!(matches!(l.lookup("m_a").unwrap().kind, SlotKind::Struct));
        // tag (1) + U256 (32) → two slots; next member at slot 2.
        assert_eq!(l.lookup("m_x").unwrap().slot, 2);
    }
}
