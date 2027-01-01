// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! Lean codegen — per-entity CREATE2-style `address` derivation (P3.4).
//!
//! For every entity `E` we emit:
//!
//! ```text
//! /-- Deployer for `E`. Per-program constant — abstracts the EVM
//!     factory's `address(this)` argument. -/
//! def E.deployer : Cambrian.Address := <fnv1a_addr E.name>
//!
//! /-- Init-code hash for `E`. Per-entity constant — abstracts the
//!     hash of the bytecode + ABI surface emitted by the EVM target. -/
//! def E.initCodeHash : BitVec 256 := <fnv1a_256 E.name>
//!
//! /-- Preserve every identity field before hashing. -/
//! def E.identityFields (id : E.Identity) : List Nat := <encoder>
//! def E.salt (id : E.Identity) : BitVec 256 :=
//!   Cambrian.identitySalt "E" (E.identityFields id)
//!
//! /-- Deterministic address of the `E` instance at `id`. -/
//! def E.address (id : E.Identity) : Cambrian.Address :=
//!   Cambrian.create2Address E.deployer (E.salt id) E.initCodeHash
//! ```
//!
//! **Abstract vs runtime (PM-025):** these FNV-derived constants and the
//! opaque `create2Address` are a deterministic abstract model for
//! proofs — they are **not** numerically equal to EVM
//! `CambrianFactory.predict*` (Keccak-256 CREATE2 with `salt = 0` and
//! identity folded into init-code). The factory remains the runtime
//! oracle; Lean addresses stay abstract.
//!
//! **No injectivity axiom.** The digest and the finite-width address space
//! both permit collisions, so an injectivity axiom proves `False`. Entities
//! with identity members instead get
//!
//! ```text
//! def addressCollisionFree : Prop :=
//!   ∀ id₁ id₂ : Identity, address id₁ = address id₂ → id₁ = id₂
//! ```
//!
//! It is false whenever the entity's identities do not fit in 160 bits (any
//! `Nat` / `U256` field, or fields wider than 160 bits together): an injective
//! map into 2^160 addresses is impossible, so a theorem that assumes it says
//! nothing. A proof that needs distinct instance addresses assumes that the
//! specific addresses it compares are distinct. The predictable profile keeps its pinned emission (field
//! encodings combined by XOR, no `identityFields` / `addressCollisionFree`),
//! which `cambrian-predict` mirrors.
//!
//! This codegen is purely structural — it is invoked from
//! [`lean_entity::gen_entity`] after `State` / `Identity` / `default`,
//! so the address def lives in the same `namespace <Entity>` block.

use super::super::core::types::lean_enum_ctor;
use crate::analysis::identity_encoding::{identity_encoding, IdentityEncoding};
use crate::ast::{Entity, Member, Program, Type};

/// Emit the address-derivation definitions for a single entity into
/// the provided buffer. Caller is responsible for namespace framing
/// (we use bare `def State.X` style, matching the rest of
/// `lean_entity.rs`'s emission convention).
pub fn emit_address(
    out: &mut String,
    program: &Program,
    entity: &Entity,
    nat: bool,
    predictable: bool,
) {
    let identity_members: Vec<&Member> = entity.members.iter().filter(|m| m.is_identity).collect();

    let deployer_hex = entity_deployer_addr(&entity.name);
    let init_hex = format_init_hash(entity_init_code_hash(&entity.name));

    out.push_str(&format!(
        "/-- Deployer for `{ename}`. Per-program constant; abstracts the EVM\n    factory's `address(this)` argument. -/\ndef deployer : Cambrian.Address :=\n  0x{deployer:040x}#160\n\n",
        ename = entity.name,
        deployer = deployer_hex,
    ));

    out.push_str(&format!(
        "/-- Init-code hash for `{ename}`. Per-entity constant; abstracts the\n    hash of the bytecode + ABI surface emitted by the EVM target. -/\ndef initCodeHash : BitVec 256 :=\n  0x{init}#256\n\n",
        ename = entity.name,
        init = init_hex,
    ));

    if predictable {
        out.push_str("/-- Encode the identity tuple into the CREATE2 salt. -/\n");
        out.push_str("def salt (id : Identity) : BitVec 256 :=\n");
        out.push_str(&format!("  {}\n\n", predictable_salt_expr(&identity_members, nat)));
    } else {
        let fields: Vec<String> = identity_members
            .iter()
            .map(|member| identity_field_nat(program, entity, member, nat))
            .collect();
        out.push_str("/-- Ordered, lossless scalar identity fields before hashing. -/\n");
        out.push_str(&format!(
            "def identityFields (id : Identity) : List Nat :=\n  [{}]\n\n",
            fields.join(", ")
        ));
        out.push_str("/-- Abstract identity digest; no collision-freedom law is asserted. -/\n");
        out.push_str(&format!(
            "def salt (id : Identity) : BitVec 256 :=\n  Cambrian.identitySalt \"{}\" (identityFields id)\n\n",
            entity.name
        ));
    }

    out.push_str(&format!(
        "/-- Deterministic address of the `{ename}` instance at `id`. -/\ndef address (id : Identity) : Cambrian.Address :=\n  Cambrian.create2Address deployer (salt id) initCodeHash\n\n",
        ename = entity.name,
    ));

    if !identity_members.is_empty() && !predictable {
        out.push_str(&format!(
            "/-- Distinct `{ename}` identities get distinct addresses. False whenever\n    `{ename}`'s identities do not fit in 160 bits (pigeonhole), and then a\n    theorem that assumes it holds vacuously: do not assume it. A proof that\n    needs distinct addresses assumes that the ones it compares are distinct\n    (`address id₁ ≠ address id₂`). -/\ndef addressCollisionFree : Prop :=\n  ∀ id₁ id₂ : Identity, address id₁ = address id₂ → id₁ = id₂\n\n",
            ename = entity.name,
        ));
    }
}

/// Lossless `Nat` encoding of one identity field (default profile).
fn identity_field_nat(program: &Program, entity: &Entity, member: &Member, nat: bool) -> String {
    let encoding = identity_encoding(program, entity, &member.ty)
        .expect("L17: unsupported identity must be rejected before Lean emission");
    let value = format!("id.{}", member.name);
    match encoding {
        IdentityEncoding::Unsigned if nat => value,
        IdentityEncoding::Natural => value,
        IdentityEncoding::Signed if nat => {
            format!("(match {value} with | .ofNat n => 2 * n | .negSucc n => 2 * n + 1)")
        }
        IdentityEncoding::Unsigned | IdentityEncoding::Signed | IdentityEncoding::Word => {
            format!("{value}.toNat")
        }
        IdentityEncoding::Boolean => format!("(if {value} then 1 else 0)"),
        IdentityEncoding::Enumeration(variants) => {
            let arms = variants
                .iter()
                .enumerate()
                .map(|(i, name)| format!("| .{} => {i}", lean_enum_ctor(name)))
                .collect::<Vec<_>>()
                .join(" ");
            format!("(match {value} with {arms})")
        }
    }
}

/// Predictable-profile salt, pinned by `cambrian-predict`: singletons use
/// `0#256`, one field is encoded directly, several fields are XOR-combined.
/// User-defined field types degrade to a `0#256` placeholder.
fn predictable_salt_expr(identity_members: &[&Member], nat: bool) -> String {
    if identity_members.is_empty() {
        return "0#256".to_string();
    }
    identity_members
        .iter()
        .map(|m| predictable_encode_field(&m.name, &m.ty, nat))
        .collect::<Vec<_>>()
        .join(" ^^^ ")
}

fn predictable_encode_field(name: &str, ty: &Type, nat: bool) -> String {
    match ty {
        Type::Simple(t) => match t.as_str() {
            "bool" => format!("(if id.{name} then 1#256 else 0#256)"),
            "i8" | "i16" | "i32" | "i64" | "i128" if nat => format!("(BitVec.ofInt 256 id.{name})"),
            "u8" | "u16" | "u32" | "u64" | "u128" | "U256" | "uint256" if nat => {
                format!("(BitVec.ofNat 256 id.{name})")
            }
            "u8" | "u16" | "u32" | "u64" | "u128" | "i8" | "i16" | "i32" | "i64" | "i128"
            | "address" | "pubkey" => format!("Cambrian.castWidth 256 id.{name}"),
            "U256" | "uint256" => format!("id.{name}"),
            _ => format!(
                "0#256 /- TODO: encode identity field `{name}` of user-defined type `{t}` -/"
            ),
        },
        _ => format!("0#256 /- TODO: encode identity field `{name}` of non-primitive type -/"),
    }
}

/// FNV-1a 32-bit hash mixed into a 128-bit constant, then widened to the
/// 160-bit address type. Deterministic and side-effect-free, but not
/// guaranteed distinct across entity names and not an EVM factory address.
fn entity_deployer_addr(name: &str) -> u128 {
    // Pack the 32-bit hash into the low 32 bits and salt the upper
    // bits with a different seed to avoid collisions between
    // `deployer` and `initCodeHash`-derived addresses (latter is 256
    // bits, not 160, so they can't accidentally compare equal in
    // user proofs).
    let h = fnv1a_32(name.as_bytes()) as u128;
    let salted = (h ^ 0x_DEAD_BEEF_u128) & 0xFFFF_FFFF;
    // Spread the 32-bit hash across the 128-bit host accumulator.
    salted
        | ((salted ^ 0x_FACE_u128) << 32)
        | ((salted ^ 0xCAFE_u128) << 64)
        | ((salted ^ 0xBABE_u128) << 96)
}

/// FNV-1a 256-bit hash (4× FNV-1a-64 with different seeds, packed).
/// Same rationale as `entity_deployer_addr`.
fn entity_init_code_hash(name: &str) -> [u64; 4] {
    let h0 = fnv1a_64_seeded(name.as_bytes(), 0xCBF2_9CE4_8422_2325);
    let h1 = fnv1a_64_seeded(name.as_bytes(), 0x9E37_79B9_7F4A_7C15);
    let h2 = fnv1a_64_seeded(name.as_bytes(), 0xBB67_AE85_84CA_A73B);
    let h3 = fnv1a_64_seeded(name.as_bytes(), 0x3C6E_F372_FE94_F82B);
    [h0, h1, h2, h3]
}

const FNV1A_32_OFFSET: u32 = 0x811c_9dc5; // Fowler–Noll–Vo FNV-1a offset basis
const FNV1A_32_PRIME: u32 = 0x0100_0193; // FNV-1a 32-bit prime

fn fnv1a_32(bytes: &[u8]) -> u32 {
    let mut h = FNV1A_32_OFFSET;
    for b in bytes {
        h ^= *b as u32;
        h = h.wrapping_mul(FNV1A_32_PRIME);
    }
    h
}

const FNV1A_64_PRIME: u64 = 0x0000_0100_0000_01B3;

fn fnv1a_64_seeded(bytes: &[u8], seed: u64) -> u64 {
    let mut h = seed;
    for b in bytes {
        h ^= *b as u64;
        h = h.wrapping_mul(FNV1A_64_PRIME);
    }
    h
}

// `entity_init_code_hash` returns 4 × u64; format it into a 256-bit hex
// constant `(h0 << 192) | (h1 << 128) | (h2 << 64) | h3`. The
// Rust-side helper composes the hex from the four chunks so the
// generated Lean source has a single `0x...#256` literal.
//
// We use `LowerHex` formatting at the call site rather than a dedicated
// helper because the chunks have a stable layout.

// The format string in `emit_address` uses `{init:064x}` against
// `entity_init_code_hash(...)`'s output. Implement `LowerHex` for the
// 4-chunk array via a wrapper.
impl std::fmt::LowerHex for InitHash {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let [h0, h1, h2, h3] = self.0;
        // Big-endian: h0 is the most significant chunk.
        write!(f, "{:016x}{:016x}{:016x}{:016x}", h0, h1, h2, h3,)
    }
}

struct InitHash([u64; 4]);

// Public format-friendly conversion used by `emit_address`. We can't
// directly call `format!("{:064x}", [u64;4])` because primitive array
// types don't implement `LowerHex`. Wrap the array in `InitHash`
// before formatting.
fn format_init_hash(h: [u64; 4]) -> String {
    format!("{:064x}", InitHash(h))
}

