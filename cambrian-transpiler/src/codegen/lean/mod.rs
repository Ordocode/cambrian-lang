// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

//! Lean codegen — orchestrator + `OutputBackend` impl.
//!
//! See `docs/PLAN_LEAN_TARGET.md` for the phased plan. This module is
//! the public face of the Lean cluster (analogous to `codegen::evm`)
//! and currently emits the **P0 scaffolding**: a Lake project with
//! the vendored `Cambrian.Prelude`, a per-entity `Cambrian/Generated/<E>.lean`
//! file containing namespace + empty `State` / `Identity` / projection,
//! and the `lean-toolchain` pin.

pub(crate) mod checked;
pub mod core;
mod entity;
pub mod evm;
pub(crate) mod expr;
mod member;
pub(crate) use member::lean_lowering_errors;
mod route;

use crate::ast::{Entity, Program, Route};
use crate::project::{Project, ProjectConfig};

use self::core::pure::gen_pure_module;
use self::entity::{gen_all_routes_files, gen_entity};
use self::evm::dispatch::gen_dispatch_module;
use self::evm::extern_::gen_extern_module;
use self::evm::spec::{entity_has_specs, gen_spec_module};
use self::evm::world::gen_world_module;
use super::adapter::OutputBackend;

/// Default Lean toolchain pinned by the transpiler. Users can override
/// via `project.yaml`'s future `lean.lean_toolchain` field (P0 ships
/// only the constant).
pub const DEFAULT_LEAN_TOOLCHAIN: &str = "leanprover/lean4:v4.29.1";

/// Hermetically vendored domain-free Core (`Cambrian/Core.lean`).
const CORE_LEAN: &str = include_str!("../../../assets/lean-prelude/Cambrian/Core.lean");

/// Hermetically vendored EVM-domain module (`Cambrian/Evm.lean`) — MsgCtx,
/// WorldState, and the swappable crypto-intrinsic region.
const EVM_LEAN: &str = include_str!("../../../assets/lean-prelude/Cambrian/Evm.lean");

/// The vendored `parseRadixNatCore?` reads its digits last-first ("12" is
/// 21). The default profile replaces it with a fold that reads the most
/// significant digit first; the predictable profile is frozen and keeps the
/// vendored text.
const PARSE_RADIX_LEGACY: &str = "def parseRadixNatCore? (chars : List Char) (base : Nat) : Option Nat :=
  match chars with
  | [] => some 0
  | c :: rest =>
    match charRadixDigit c base with
    | none => none
    | some d =>
      match parseRadixNatCore? rest base with
      | none => none
      | some n => some (n * base + d)
";
const PARSE_RADIX_IN_ORDER: &str = "/-- The digits `chars`, most significant first, after the value `acc` read
so far. -/
def parseRadixNatAcc? (chars : List Char) (base acc : Nat) : Option Nat :=
  match chars with
  | [] => some acc
  | c :: rest =>
    match charRadixDigit c base with
    | none => none
    | some d => parseRadixNatAcc? rest base (acc * base + d)

def parseRadixNatCore? (chars : List Char) (base : Nat) : Option Nat :=
  parseRadixNatAcc? chars base 0
";

fn core_parse_digits_in_order(core: String) -> String {
    assert!(core.contains(PARSE_RADIX_LEGACY), "Core.lean: `parseRadixNatCore?` anchor");
    core.replacen(PARSE_RADIX_LEGACY, PARSE_RADIX_IN_ORDER, 1)
}

/// The vendored map keeps its entries newest first, while the EVM's key array
/// keeps a known key in place, appends a new one and fills a removed key's slot
/// with the last. A member that is iterated has that array next to it
/// (`<m>_keys`), but a `pure fn` gets the map alone, so its folds ran in another
/// order. The default profile keeps the entries themselves in the EVM's order;
/// the predictable profile is frozen and keeps the vendored text.
const MAP_INSERT_LEGACY: &str = "(k : K) (v : V) : AddressMap K V :=
    (k, v) :: m.filter fun p => p.1 ≠ k
";
const MAP_INSERT_IN_ORDER: &str = "(k : K) (v : V) : AddressMap K V :=
    match m with
    | [] => [(k, v)]
    | p :: rest => if p.1 = k then (k, v) :: rest else p :: insert rest k v
";
const MAP_REMOVE_LEGACY: &str = "  def remove {K V : Type} [DecidableEq K] (m : AddressMap K V) (k : K) : AddressMap K V :=
    m.filter fun p => p.1 ≠ k
";
const MAP_REMOVE_IN_ORDER: &str = "  /-- The last entry takes the removed one's slot. A list that repeats a key is no
  map the program builds; removing from it still removes every entry of `k`. -/
  def remove {K V : Type} [DecidableEq K] (m : AddressMap K V) (k : K) : AddressMap K V :=
    if k ∈ m.map Prod.fst ∧ (m.map Prod.fst).Nodup then
      match m.getLast? with
      | none => m
      | some last => if last.1 = k then m.dropLast else m.dropLast.map fun p => if p.1 = k then last else p
    else m.filter fun p => p.1 ≠ k
";
/// What [`MAP_INSERT_IN_ORDER`] and [`MAP_REMOVE_IN_ORDER`] do to a lookup.
const MAP_LEMMAS: &str = include_str!("../../../assets/lean-prelude/Cambrian/MapLemmas.lean");

fn core_maps_in_evm_order(core: String) -> String {
    let mut core = core;
    let end = "end AddressMap\n";
    for (from, to) in [
        (MAP_INSERT_LEGACY, MAP_INSERT_IN_ORDER.to_string()),
        (MAP_REMOVE_LEGACY, MAP_REMOVE_IN_ORDER.to_string()),
        (end, format!("\n{}{end}", strip_repo_license_header(MAP_LEMMAS))),
    ] {
        assert_eq!(core.matches(from).count(), 1, "Core.lean: map anchor `{from}`");
        core = core.replacen(from, &to, 1);
    }
    core
}

/// Thin Prelude facade (`import Core` + `import Evm`). Emitters still write
/// `Cambrian/Prelude.lean` so existing `import Cambrian.Prelude` keeps working.
const PRELUDE_LEAN: &str = include_str!("../../../assets/lean-prelude/Cambrian/Prelude.lean");

/// Computable SHA-256 (FIPS 180-4), emitted for `lean.sha256: concrete` (P12b).
const SHA256_LEAN: &str = include_str!("../../../assets/lean-prelude/Cambrian/Sha256.lean");

/// Hermetically vendored `Cambrian.SimpAttrs.lean` — registers the
/// Cambrian `simp` sets in a base module Core imports (a
/// `register_simp_attr` set cannot be applied in its own module).
const SIMP_ATTRS_LEAN: &str = include_str!("../../../assets/lean-prelude/Cambrian/SimpAttrs.lean");

/// Executable EVM-intrinsic reference models (computable, deterministic,
/// non-cryptographic). Spliced into `EVM_LEAN`'s intrinsics region to
/// produce the executable-intrinsics prelude variant.
const INTRINSICS_EXEC_LEAN: &str =
    include_str!("../../../assets/lean-prelude/Cambrian/IntrinsicsExec.lean");

/// Escrow-profile Prelude support (phase B, item B4): the `Cambrian.tryOr`
/// combinator the predictable route bodies reference. Appended to the emitted
/// `Cambrian/Prelude.lean` facade ONLY when `lean.emission_profile: predictable`
/// is active (see [`prelude_with_predictable`]); the default profile emits the
/// facade byte-identically without it.
#[cfg(feature = "predictable-profile")]
const PREDICTABLE_LEAN: &str = include_str!("../../../assets/lean-prelude/Cambrian/Predictable.lean");

/// Sentinel marking the start of the swappable crypto-intrinsic region in
/// `EVM_LEAN` (kept in the output; only the text *between* the markers is
/// replaced).
const INTRINSICS_BEGIN: &str = "-- CAMBRIAN:INTRINSICS:BEGIN\n";
/// Sentinel marking the end of the swappable crypto-intrinsic region.
const INTRINSICS_END: &str = "-- CAMBRIAN:INTRINSICS:END";

/// Same grant as generated Solidity: emitted support code is not GPL.
/// The user chooses the license for the Lake project (see README).
const EMITTED_SUPPORT_SPDX: &str = "-- SPDX-License-Identifier: UNLICENSED\n";

/// Drop a leading Cambrian copyright / SPDX block from a vendored Lean asset.
/// Only leading lines are removed so a splice fragment cannot leak a GPL
/// header into the middle of another module.
fn strip_repo_license_header(src: &str) -> &str {
    let mut rest = src;
    loop {
        let after_ws = rest.trim_start_matches(['\n', '\r']);
        let line_end = after_ws.find('\n').unwrap_or(after_ws.len());
        let line = after_ws[..line_end].trim_end_matches('\r').trim_end();
        if line.starts_with("-- Copyright") || line.starts_with("-- SPDX-License-Identifier:") {
            rest = if line_end < after_ws.len() {
                &after_ws[line_end + 1..]
            } else {
                ""
            };
            continue;
        }
        break;
    }
    rest.trim_start_matches(['\n', '\r'])
}

/// Prepend [`EMITTED_SUPPORT_SPDX`] to an already-stripped Lean body.
fn with_unlicensed_spdx(body: &str) -> String {
    let body = body.trim_start_matches(['\n', '\r']);
    let mut out = String::with_capacity(EMITTED_SUPPORT_SPDX.len() + body.len() + 1);
    out.push_str(EMITTED_SUPPORT_SPDX);
    out.push_str(body);
    if !body.is_empty() && !body.ends_with('\n') {
        out.push('\n');
    }
    out
}

/// Emit a standalone Lean support module (prelude, SimpAttrs, plausible
/// harness): strip the in-repo GPL header and tag the copy `UNLICENSED`.
pub(crate) fn emit_support_lean(src: &str) -> String {
    with_unlicensed_spdx(strip_repo_license_header(src))
}

/// Vendored Core module (domain-free). Header rewritten on emit; body is
/// the in-repo asset.
fn core_lean() -> String {
    emit_support_lean(CORE_LEAN)
}

/// Thin Prelude facade (`import SimpAttrs` + Core + Evm). Always emitted
/// as `Cambrian/Prelude.lean`; predictable support may be appended via [`prelude_with_predictable`].
fn prelude_facade() -> String {
    emit_support_lean(PRELUDE_LEAN)
}

/// Vendored Evm module with opaque intrinsics (FV default).
fn evm_opaque() -> String {
    emit_support_lean(EVM_LEAN)
}

/// Evm module with its opaque intrinsic region replaced by the executable
/// reference models (`IntrinsicsExec.lean`). The `BEGIN`/`END` marker lines are
/// preserved as anchors. Panics only on a malformed vendored asset (missing
/// markers), which a transpiler unit test guards against.
fn evm_executable() -> String {
    let evm = strip_repo_license_header(EVM_LEAN);
    let begin_at = evm
        .find(INTRINSICS_BEGIN)
        .expect("Evm.lean must contain the CAMBRIAN:INTRINSICS:BEGIN marker");
    let inner_start = begin_at + INTRINSICS_BEGIN.len();
    let end_at = evm[inner_start..]
        .find(INTRINSICS_END)
        .map(|off| inner_start + off)
        .expect("Evm.lean must contain the CAMBRIAN:INTRINSICS:END marker");
    let splice = strip_repo_license_header(INTRINSICS_EXEC_LEAN);
    let mut body = String::with_capacity(evm.len() + splice.len());
    body.push_str(&evm[..inner_start]);
    body.push_str(splice);
    if !splice.ends_with('\n') {
        body.push('\n');
    }
    body.push_str(&evm[end_at..]);
    with_unlicensed_spdx(&body)
}

/// Executable Evm module for the plausible overlay / sidecar. Outside the
/// predictable profile it carries the same default-profile splices as the main
/// prelude (`evm_default_profile`), so the overlay tests the model the
/// generated statements are written against.
pub(crate) fn evm_executable_for_profile(predictable: bool) -> String {
    let evm = evm_executable();
    if predictable {
        evm
    } else {
        evm_default_profile(evm, true)
    }
}

/// Default-profile splices of the vendored Evm module, shared by the main
/// prelude and the executable plausible copy.
fn evm_default_profile(evm: String, exec: bool) -> String {
    let evm = evm_call_effect(evm);
    evm_address_premise(
        evm_abi_encoding(
            evm_identity_salt(evm_address_guidance(evm_self_transfer_checked(evm), exec), exec),
            exec,
        ),
        exec,
    )
}

/// Adds `Effect.call`, the `~> dest` that a deploy of `dest` is not: on the EVM a
/// deploy calls the factory. The predictable profile keeps `Effect.to`.
fn evm_call_effect(evm: String) -> String {
    let mut evm = evm;
    for (anchor, add) in [
        (
            "  /-- `m(args) ~> dest`: a call to `dest` carrying the message `m(args)`. -/\n",
            "  /-- `~> dest` in a program that deploys: a call to `dest` other than the deploy of `dest`. -/\n  \
             | call (target : Address) (isDeploy : K → Bool)\n",
        ),
        (
            "  | .msg a k :: ps, e :: es =>",
            "  | .call a d :: ps, e :: es => e.target = a ∧ d e.kind = false ∧ Effect.Matches ps es\n",
        ),
    ] {
        let at = evm.find(anchor).unwrap_or_else(|| panic!("Evm.lean: `Effect` anchor `{anchor}`"));
        evm.insert_str(at, add);
    }
    evm
}

/// Add `Cambrian.identitySalt` (the digest behind default-profile
/// `<Entity>.salt`). The predictable profile derives salts without it and keeps
/// the vendored Evm module byte-identical, so this splice is default-only.
fn evm_identity_salt(evm: String, exec: bool) -> String {
    const OPAQUE_ANCHOR: &str = "/-- Deterministic-address derivation (`CREATE2`).";
    const OPAQUE_DECL: &str = "/-- Digest of an entity's full ordered identity fields. This is an abstract
hash, not an injective function or the EVM ABI/CREATE2 encoding. -/
opaque identitySalt (entityName : String) (fields : List Nat) : BitVec 256

";
    const EXEC_ANCHOR: &str =
        "def hashWordsCore (xs : List (BitVec 256)) : BitVec 256 :=\n  xs.foldl hashStep 0xcbf29ce484222325#256\n";
    const EXEC_DECL: &str = "
/-- Executable identity digest. Length-framed UTF-8 name and decimal naturals
preserve all input bits and field boundaries before hashing. The digest is
noncryptographic test machinery, not ABI/Keccak or an injectivity guarantee. -/
@[irreducible] def identitySalt (entityName : String) (fields : List Nat) : BitVec 256 :=
  let frame (s : String) := toString s.toUTF8.size ++ \":\" ++ s
  let payload := frame entityName ++ String.join (fields.map (fun n => frame (toString n)))
  hashWordsCore (payload.toUTF8.toList.map (fun b => BitVec.ofNat 256 b.toNat))
";
    if exec {
        let at = evm
            .find(EXEC_ANCHOR)
            .expect("IntrinsicsExec.lean: hashWordsCore no longer matches the vendored form")
            + EXEC_ANCHOR.len();
        let mut out = evm;
        out.insert_str(at, EXEC_DECL);
        out
    } else {
        let at = evm
            .find(OPAQUE_ANCHOR)
            .expect("Evm.lean: create2Address doc anchor no longer matches the vendored form");
        let mut out = evm;
        out.insert_str(at, OPAQUE_DECL);
        out
    }
}

/// Add the Solidity ABI encoders and the byte-level hash hosts the default
/// profile feeds `hashOf` / `evm::keccak256*` inputs through. The predictable
/// profile keeps the vendored Evm module byte-identical (P10 wire break).
fn evm_abi_encoding(evm: String, exec: bool) -> String {
    const INTRINSICS_ANCHOR: &str = "-- CAMBRIAN:INTRINSICS:BEGIN\n";
    const ENCODERS: &str = r#"/-- Big-endian packed bytes of `value` modulo `2^(8 * bytes)`. No ABI offsets,
length words or separators: this is one `abi.encodePacked` element. -/
def abiPackedNat (bytes : Nat) (value : Nat) : Bytes :=
  (List.range bytes).map fun i => BitVec.ofNat 8 (value / 2 ^ (8 * (bytes - 1 - i)))

/-- Two's-complement packed bytes; a 32-byte width is the sign-extended ABI word. -/
def abiPackedInt (bytes : Nat) (value : Int) : Bytes :=
  abiPackedNat bytes (BitVec.ofInt (bytes * 8) value).toNat

def abiPackedString (value : String) : Bytes :=
  value.toUTF8.data.toList.map fun byte => BitVec.ofNat 8 byte.toNat

/-- One already encoded ABI tuple element. The source type decides whether it
sits in the head (static) or behind an offset word in the tail (dynamic). -/
inductive AbiTuplePart where
  | staticPart (encoded : Bytes)
  | dynamicPart (encoded : Bytes)

/-- ABI encoding of dynamic bytes: length word, payload, right zero padding. -/
def abiEncodeBytes (value : Bytes) : Bytes :=
  abiPackedNat 32 value.length ++ value ++
    List.replicate ((32 - value.length % 32) % 32) (0#8)

namespace AbiTuplePart

def headSize : AbiTuplePart → Nat
  | .staticPart encoded => encoded.length
  | .dynamicPart _ => 32

def tail : AbiTuplePart → Bytes
  | .staticPart _ => []
  | .dynamicPart encoded => encoded

def heads : List AbiTuplePart → Nat → Bytes
  | [], _ => []
  | .staticPart encoded :: rest, offset => encoded ++ heads rest offset
  | .dynamicPart encoded :: rest, offset =>
      abiPackedNat 32 offset ++ heads rest (offset + encoded.length)

end AbiTuplePart

/-- `abi.encode` tuple: static heads and offset words, then the dynamic tails.
Offsets count from the start of the tuple. -/
def abiEncodeTuple (parts : List AbiTuplePart) : Bytes :=
  AbiTuplePart.heads parts (parts.foldl (fun size part => size + part.headSize) 0) ++
    parts.flatMap AbiTuplePart.tail

/-- Source identities for layouts that have no exact serializer here. -/
inductive EncodingScope where
  | program
  | entity (name : String)
  | library (name : String)
  deriving DecidableEq, Repr

inductive EncodingSourceType where
  | integer (bits : Nat) (signed : Bool)
  | boolean | address | string | bytes | data
  | fixedBytes (bytes : Nat)
  | record (scope : EncodingScope) (name : String)
  | enumeration (scope : EncodingScope) (name : String)
  | application (name : String) (arguments : List EncodingSourceType)
  | tuple (elements : List EncodingSourceType)
  deriving Repr

inductive EncodingMode where
  | structured | packed
  deriving DecidableEq, Repr

/-- An explicit overapproximation for layouts without an exact serializer. The
mode, the ordered source types and the values stay inputs; no ABI, padding or
cross-type equation is asserted. -/
opaque abstractEncoding (mode : EncodingMode) (types : List EncodingSourceType)
    {α : Type} (values : α) : Bytes

"#;
    const OPAQUE_ANCHOR: &str = "/-- Deterministic-address derivation (`CREATE2`).";
    const OPAQUE_HOSTS: &str = "/-- Keccak-256 over exact bytes. Opaque: equal inputs give equal results by
congruence; no injectivity or cryptographic equation is assumed. -/
opaque keccakBytes (bytes : Bytes) : U256

/-- SHA-256 over exact packed bytes. Opaque in every prelude variant. -/
opaque sha256PackedHost (bytes : Bytes) : U256

";
    const EXEC_ANCHOR: &str =
        "def hashWordsCore (xs : List (BitVec 256)) : BitVec 256 :=\n  xs.foldl hashStep 0xcbf29ce484222325#256\n";
    const EXEC_HOSTS: &str = "
/-- Executable byte hash (noncryptographic test machinery, not Keccak). -/
@[irreducible] def keccakBytes (bytes : Bytes) : U256 :=
  hashWordsCore (bytes.map fun byte => BitVec.ofNat 256 byte.toNat)

/-- SHA-256 stays an abstract host, also in the executable variant. -/
opaque sha256PackedHost (bytes : Bytes) : U256
";
    let mut out = evm;
    let at = out
        .find(INTRINSICS_ANCHOR)
        .expect("Evm.lean must contain the CAMBRIAN:INTRINSICS:BEGIN marker");
    out.insert_str(at, ENCODERS);
    if exec {
        let at = out
            .find(EXEC_ANCHOR)
            .expect("IntrinsicsExec.lean: hashWordsCore no longer matches the vendored form")
            + EXEC_ANCHOR.len();
        out.insert_str(at, EXEC_HOSTS);
    } else {
        let at = out
            .find(OPAQUE_ANCHOR)
            .expect("Evm.lean: create2Address doc anchor no longer matches the vendored form");
        out.insert_str(at, OPAQUE_HOSTS);
    }
    out
}

/// `WorldState.transfer` with the balance check ahead of the self-transfer
/// short-circuit: an EVM `CALL` with value reverts on insufficient balance even
/// when `to == address(this)`. The predictable profile keeps the vendored guard
/// order, which is part of its digest, until the next vk regeneration.
/// Default profile: the opaque `create2Address` doc no longer tells proofs to
/// assume `<Entity>.addressCollisionFree`, which is false for identities wider
/// than 160 bits. The predictable profile keeps the vendored text (R1); the
/// executable variant replaces the whole intrinsics block.
fn evm_address_guidance(evm: String, exec: bool) -> String {
    const VENDORED: &str = "so an injectivity axiom proves `False`. Proofs that need distinct
instance addresses take `<Entity>.addressCollisionFree` as a hypothesis.
";
    const GUIDANCE: &str = "so an injectivity axiom proves `False`. For the same reason
`<Entity>.addressCollisionFree` is false whenever the entity's identities do
not fit in 160 bits, and a theorem that assumes it holds vacuously. Proofs that
need distinct instance addresses assume that the specific addresses they compare
are distinct (`E.address id₁ ≠ F.address id₂`).
";
    if exec {
        assert!(!evm.contains(VENDORED), "IntrinsicsExec.lean: the executable variant gained the opaque doc");
        return evm;
    }
    assert!(evm.contains(VENDORED), "Evm.lean: the create2Address doc no longer matches the vendored form");
    evm.replacen(VENDORED, GUIDANCE, 1)
}

/// Default profile: the premise form of generated statements' address
/// assumptions (plan `lean-scenario-address-distinctness`). Decided goal-first,
/// so a statement whose goal does not depend on the opaque addresses is still
/// closed by `decide`.
/// The executable variant (plausible overlay, `lean.intrinsics: executable`)
/// also decides a bare premise, which Plausible needs for a premise sampled
/// in a precondition; addresses are computable there.
fn evm_address_premise(evm: String, exec: bool) -> String {
    const ANCHOR: &str = "/-! ## EVM blockchain model (P3)";
    const EXEC_DECIDABLE: &str = r#"/-- Executable models only: addresses compute, so a premise is decided as
the inequality it unfolds to. -/
instance AddressPremise.instDecidable (a b : Address) : Decidable (AddressPremise a b) :=
  inferInstanceAs (Decidable (a ≠ b))

"#;
    const PREMISE: &str = r#"/-- `a ≠ b` as a premise of a generated statement: an instance's CREATE2
address differs from another instance's, from an address literal of the
scenario or from zero (plan `lean-scenario-address-distinctness`). The
generated Foundry test asserts the same inequality against the factory's
prediction. -/
def AddressPremise (a b : Address) : Prop := a ≠ b

@[simp] theorem addressPremise_iff (a b : Address) : AddressPremise a b ↔ a ≠ b := Iff.rfl

/-- `AddressPremise a b → goal` is decided goal-first: a true goal needs no
address, so `decide` never has to evaluate an opaque one. -/
instance (priority := high) AddressPremise.decImp (a b : Address) (q : Prop) [Decidable q] :
    Decidable (AddressPremise a b → q) :=
  if hq : q then isTrue (fun _ => hq)
  else if hp : a = b then isTrue (fun h => absurd hp h)
  else isFalse (fun h => hq (h hp))

"#;
    assert!(evm.contains(ANCHOR), "Evm.lean: the blockchain-model header moved");
    let exec_decidable = if exec { EXEC_DECIDABLE } else { "" };
    evm.replacen(ANCHOR, &format!("{PREMISE}{exec_decidable}{ANCHOR}"), 1)
}

fn evm_self_transfer_checked(evm: String) -> String {
    const VENDORED: &str = "    if src = dst then\n      .ok w\n    else if w.balances src < v then\n      .error TransferError.insufficientBalance\n";
    const CHECKED: &str = "    if w.balances src < v then\n      .error TransferError.insufficientBalance\n    else if src = dst then\n      .ok w\n";
    assert!(
        evm.contains(VENDORED),
        "Evm.lean: WorldState.transfer guard no longer matches the vendored form"
    );
    evm.replacen(VENDORED, CHECKED, 1)
}

/// Append the predictable-profile support section ([`PREDICTABLE_LEAN`], marked
/// `-- CAMBRIAN:PREDICTABLE:BEGIN/END`) to the Prelude facade. Called only when
/// the predictable emission profile is active, so the legacy facade stays
/// byte-identical. Escrow defs land in module `Cambrian.Prelude` after the
/// Core/Evm imports, so `import Cambrian.Prelude` still sees them.
fn prelude_with_predictable(base: String) -> String {
    #[cfg(feature = "predictable-profile")]
    {
        let mut out = base;
        if !out.ends_with('\n') {
            out.push('\n');
        }
        out.push('\n');
        let extra = strip_repo_license_header(PREDICTABLE_LEAN);
        out.push_str(extra);
        if !extra.ends_with('\n') {
            out.push('\n');
        }
        out
    }
    #[cfg(not(feature = "predictable-profile"))]
    {
        base
    }
}

/// Emit the three prelude modules (Core / Evm / Prelude facade), honouring
/// `exec` for the Evm intrinsic splice and optionally appending predictable support to
/// the facade. Shared by single-file `extra_files` and project emission.
/// Emit `Cambrian/Sha256.lean` and import it from the Prelude facade.
fn add_sha256_module(files: &mut Vec<(String, String)>) {
    const ANCHOR: &str = "import Cambrian.Evm\n";
    let prelude = files
        .iter_mut()
        .find(|(path, _)| path == "Cambrian/Prelude.lean")
        .expect("lean.sha256: concrete needs the emitted prelude");
    let at = prelude.1.find(ANCHOR).expect("Prelude.lean: `import Cambrian.Evm` anchor") + ANCHOR.len();
    prelude.1.insert_str(at, "import Cambrian.Sha256\n");
    files.push(("Cambrian/Sha256.lean".to_string(), emit_support_lean(SHA256_LEAN)));
}

fn emit_prelude_files(exec: bool, predictable: bool) -> Vec<(String, String)> {
    let evm = if exec { evm_executable() } else { evm_opaque() };
    let evm = if predictable { evm } else { evm_default_profile(evm, exec) };
    let prelude = if predictable {
        prelude_with_predictable(prelude_facade())
    } else {
        prelude_facade()
    };
    let core = if predictable { core_lean() } else { core_maps_in_evm_order(core_parse_digits_in_order(core_lean())) };
    vec![
        ("Cambrian/Core.lean".to_string(), core),
        ("Cambrian/Evm.lean".to_string(), evm),
        ("Cambrian/Prelude.lean".to_string(), prelude),
    ]
}
/// True for `lean.numerics: nat`, and for an absent `lean.numerics` outside the
/// predictable profile, which is BitVec-numerics only.
pub fn lean_use_nat_numerics(config: &ProjectConfig) -> bool {
    match config.resolved_lean().numerics.as_deref() {
        Some("nat" | "Nat" | "NAT") => true,
        None => !lean_use_predictable_profile(config),
        Some(_) => false,
    }
}

/// True when `project.yaml` sets `lean.numerics: overflow-panic`.
/// Absent / `overflow-wrap` / legacy `bitvec` keep wrapping BitVec arithmetic.
pub fn lean_use_overflow_panic(config: &ProjectConfig) -> bool {
    matches!(
        config.resolved_lean().numerics.as_deref(),
        Some("overflow-panic")
    )
}

/// True when `project.yaml` sets `lean.intrinsics: executable`, selecting the
/// computable EVM-intrinsic reference models for the *main* prelude. Defaults
/// to `false` (opaque models, sound for formal verification).
pub fn lean_use_executable_intrinsics(config: &ProjectConfig) -> bool {
    matches!(
        config.resolved_lean().intrinsics.as_deref(),
        Some("executable" | "Executable" | "exec")
    )
}

/// True when `project.yaml` sets `lean.emission_profile: predictable` — the
/// pinned emission profile for PoT digest prediction (phase B,
/// `CAMBRIAN_R3_SPEC.md` §7). Absent or `"default"` (the only other
/// accepted value) keeps today's emission untouched. Any other string is
/// rejected earlier, at project-config-validation time
/// (`validate::validate_project_config`, code `F2`) — by the time codegen
/// calls this, the value is guaranteed to be `None`, `"default"`, or
/// `"predictable"`.
pub fn lean_use_predictable_profile(config: &ProjectConfig) -> bool {
    #[cfg(feature = "predictable-profile")]
    {
        matches!(
            config.resolved_lean().emission_profile.as_deref(),
            Some("predictable")
        )
    }
    #[cfg(not(feature = "predictable-profile"))]
    {
        let _ = config;
        false
    }
}

/// Predictor mirror of `route_local::transform_body_checked`. `overflow_panic`
/// and `nat_numerics` must match the **project** under analysis — do not rely on
/// TLS `use_nat_numerics()` (stale after a prior `gen_project` with different
/// `lean.numerics`; see T-ARCH-020 / RV-2).
pub fn member_transform_body_checked(
    body: &crate::ast::Expr,
    pures: &[crate::ast::PureFn],
    overflow_panic: bool,
    nat_numerics: bool,
) -> bool {
    expr::expr_forces_fail_surface_with_nat(body, pures, nat_numerics)
        || (overflow_panic && !nat_numerics && expr::expr_has_checked_binop(body))
}

/// Predictor / external mirror of [`expr::expr_forces_fail_surface`] (TLS numerics).
pub fn expr_forces_fail_surface(body: &crate::ast::Expr, pures: &[crate::ast::PureFn]) -> bool {
    expr::expr_forces_fail_surface(body, pures)
}

/// Predictor / external mirror with explicit `lean.numerics: nat` flag.
pub fn expr_forces_fail_surface_with_nat(
    body: &crate::ast::Expr,
    pures: &[crate::ast::PureFn],
    nat_numerics: bool,
) -> bool {
    expr::expr_forces_fail_surface_with_nat(body, pures, nat_numerics)
}

/// Predictor / external mirror of [`expr::pure_fn_forces_fail`].
pub fn pure_fn_forces_fail(f: &crate::ast::PureFn, pures: &[crate::ast::PureFn]) -> bool {
    expr::pure_fn_forces_fail(f, pures)
}

/// True when any member transform on `route` is a div-by-zero / narrowing fail
/// surface (predictor mirror of `route.rs::route_has_div0_or_narrow`'s transform
/// scan — body actions are covered separately by `route_can_fail_evm_lean`).
pub fn route_transforms_force_fail_surface(
    program: &Program,
    entity: &Entity,
    route: &Route,
) -> bool {
    for m in &entity.members {
        for tr in &m.transforms {
            if tr.route_name == route.name
                && expr::expr_forces_fail_surface(&tr.body, &program.pure_fns)
            {
                return true;
            }
        }
    }
    false
}

thread_local! {
    /// Per-run predictable emission flag. Seeded at the start of each
    /// `OutputBackend` entry point (and mirrored into `LeanProfile` /
    /// `LeanTypeCtx.use_predictable_profile`). Used by sites that lack a
    /// profile/`LeanExprCtx` in hand — e.g. `lower_let_binding`, iterator
    /// closure binders, and the predictable term rewriter.
    static USE_PREDICTABLE_PROFILE: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// Per-run `lean.numerics: overflow-panic` flag (mirrors
    /// `LeanProfile.overflow_panic`). Used by `route_fail_mode` when
    /// promoting routes whose transforms use checked `+`/`-`/`*`.
    static USE_OVERFLOW_PANIC: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// Per-run `lean.numerics: nat`. Div0/narrow fail-mode is BitVec-only
    /// (`nat` `/ 0` and saturating `-` are the INTENDED proof model, PW3-O-002).
    static USE_NAT_NUMERICS: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// Per-run `lean.sha256: concrete`: packed `evm::sha256` hashes with
    /// `Cambrian.SHA256.digest` instead of the opaque `sha256PackedHost`.
    static USE_SHA256_CONCRETE: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

thread_local! {
    /// Per-run module stem of each entity whose stem differs from its name
    /// ([`set_entity_modules`]).
    static ENTITY_MODULES: std::cell::RefCell<std::collections::HashMap<String, String>> =
        std::cell::RefCell::new(std::collections::HashMap::new());
    /// Per-run `World.Storage` field of each entity whose field differs from
    /// the lowered entity name ([`set_entity_modules`]).
    static ENTITY_FIELDS: std::cell::RefCell<std::collections::HashMap<String, String>> =
        std::cell::RefCell::new(std::collections::HashMap::new());
}

/// Assign every entity its module stem and its `World.Storage` field.
///
/// The stem names the `Cambrian/Generated/<stem>{,Routes,Spec,Statements}`
/// modules. It is the entity name unless one of these files would equal,
/// ignoring case, a file already taken (`P` and `p` on a case-insensitive
/// file system, an entity `PRoutes` next to `P`, an entity `World`); the
/// later entity then takes the first free `<name>_<k>`.
///
/// The storage field is the entity name with its first letter lowered
/// (`Counter` → `counter`, also giving `counter_deployed` /
/// `counter_live`), or the first free `<field>_<k>` when that collides with
/// another entity's (`P` / `p`, `P` / `P_deployed`), with an entity name
/// (whose namespace the later fields' types name) or with the structure
/// constructor `mk`.
///
/// `fixed` lists the other modules this run writes into
/// `Cambrian/Generated/`. The frozen predictable profile keeps the plain
/// spellings.
pub(crate) fn set_entity_modules(program: &Program, predictable: bool, fixed: &[&str]) {
    let mut modules = std::collections::HashMap::new();
    let mut fields = std::collections::HashMap::new();
    if !predictable {
        let mut taken: std::collections::HashSet<String> =
            fixed.iter().map(|m| m.to_lowercase()).collect();
        // A later `Storage` field's type names entity namespaces (`p.Identity`),
        // which an earlier field of the same name would capture.
        let mut taken_fields: std::collections::HashSet<String> =
            program.entities.iter().map(|e| e.name.clone()).chain(["mk".to_string()]).collect();
        for e in &program.entities {
            let files = |stem: &str| -> Vec<String> {
                ["", "Routes", "Spec", "Statements"]
                    .iter()
                    .map(|suffix| format!("{stem}{suffix}").to_lowercase())
                    .collect()
            };
            let mut stem = e.name.clone();
            let mut k = 0;
            while files(&stem).iter().any(|f| taken.contains(f)) {
                k += 1;
                stem = format!("{}_{k}", e.name);
            }
            taken.extend(files(&stem));
            if stem != e.name {
                modules.insert(e.name.clone(), stem);
            }

            let base = evm::world::lowered_entity_field_name(&e.name);
            let slots = |f: &str| [f.to_string(), format!("{f}_deployed"), format!("{f}_live")];
            let mut field = base.clone();
            let mut k = 0;
            while slots(&field).iter().any(|f| taken_fields.contains(f)) {
                k += 1;
                field = format!("{base}_{k}");
            }
            taken_fields.extend(slots(&field));
            if field != base {
                fields.insert(e.name.clone(), field);
            }
        }
    }
    ENTITY_MODULES.with(|m| *m.borrow_mut() = modules);
    ENTITY_FIELDS.with(|m| *m.borrow_mut() = fields);
}

/// The modules besides the entity modules that this run writes into
/// `Cambrian/Generated/` (as `gen_project` decides them).
fn generated_fixed_modules(program: &Program, profile: LeanProfile) -> Vec<&'static str> {
    let mut fixed = vec!["World"];
    if core::pure::program_needs_pure_import(program) {
        fixed.push("Pure");
    }
    if !gen_extern_module(program, profile).is_empty() {
        fixed.push("Extern");
    }
    if !gen_dispatch_module(program, profile).is_empty() {
        fixed.push("Dispatch");
    }
    if !profile.predictable && !evm::host::host_sites(program).fields.is_empty() {
        fixed.push("Host");
    }
    fixed
}

/// The module stem of entity `name` (see [`set_entity_modules`]).
pub(crate) fn entity_module(name: &str) -> String {
    ENTITY_MODULES.with(|m| m.borrow().get(name).cloned()).unwrap_or_else(|| name.to_string())
}

/// The `World.Storage` field of entity `name` when it is not the lowered
/// entity name (see [`set_entity_modules`]).
pub(crate) fn entity_storage_field(name: &str) -> Option<String> {
    ENTITY_FIELDS.with(|m| m.borrow().get(name).cloned())
}

/// Set the per-run predictable emission flag (called at the start of each backend
/// entry point).
pub(crate) fn set_use_predictable_profile(on: bool) {
    USE_PREDICTABLE_PROFILE.with(|c| c.set(on));
}

/// Whether the predictable emission profile is active for the current run.
pub(crate) fn use_predictable_profile() -> bool {
    USE_PREDICTABLE_PROFILE.with(|c| c.get())
}

pub(crate) fn set_use_overflow_panic(on: bool) {
    USE_OVERFLOW_PANIC.with(|c| c.set(on));
}

pub(crate) fn use_overflow_panic() -> bool {
    USE_OVERFLOW_PANIC.with(|c| c.get())
}

pub(crate) fn set_use_nat_numerics(on: bool) {
    USE_NAT_NUMERICS.with(|c| c.set(on));
}

pub(crate) fn use_nat_numerics() -> bool {
    USE_NAT_NUMERICS.with(|c| c.get())
}

pub(crate) fn set_use_sha256_concrete(on: bool) {
    USE_SHA256_CONCRETE.with(|c| c.set(on));
}

pub(crate) fn use_sha256_concrete() -> bool {
    USE_SHA256_CONCRETE.with(|c| c.get())
}

/// True when `project.yaml` sets `lean.sha256: concrete` (P12b, C36). The
/// default `opaque` keeps SHA-256 an abstract host over the exact bytes.
pub fn lean_use_sha256_concrete(config: &ProjectConfig) -> bool {
    config.resolved_lean().sha256.as_deref() == Some("concrete")
}

/// Resolve `lean.proof_helpers` from project config (defaults to `true`).
pub fn lean_emit_proof_helpers(config: &ProjectConfig) -> bool {
    config.resolved_lean().proof_helpers.unwrap_or(true)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LeanProfile {
    pub proof_helpers: bool,
    pub nat_numerics: bool,
    /// `lean.numerics: overflow-panic` — checked BitVec `+`/`-`/`*`.
    pub overflow_panic: bool,
    pub predictable: bool,
    /// Mirror of `project.yaml` `deterministic_addresses` (default `false`).
    pub deterministic_addresses: bool,
}

impl LeanProfile {
    pub const DEFAULT: Self = Self {
        proof_helpers: true,
        nat_numerics: false,
        overflow_panic: false,
        predictable: false,
        deterministic_addresses: false,
    };

    /// Single-file mode has no `project.yaml`, so it takes the project default
    /// numerics (`nat`, C35).
    pub const SINGLE_FILE: Self = Self { nat_numerics: true, ..Self::DEFAULT };

    pub fn from_config(config: &ProjectConfig) -> Self {
        Self {
            proof_helpers: lean_emit_proof_helpers(config),
            nat_numerics: lean_use_nat_numerics(config),
            overflow_panic: lean_use_overflow_panic(config),
            predictable: lean_use_predictable_profile(config),
            deterministic_addresses: config.deterministic_addresses.unwrap_or(false),
        }
    }
}

/// Lean 4 + Lake `OutputBackend`. P0 emits a self-contained Lake
/// project per Cambrian project (or per single `.cam` file in
/// single-file mode).
pub struct LeanBackend {
    /// Toolchain pin written to `lean-toolchain`.
    pub lean_toolchain: String,
    /// Whether to copy the vendored `Cambrian/Prelude.lean` into the
    /// generated project. Defaults to `true`; tests may flip this off
    /// to keep golden output focused.
    pub include_prelude: bool,
    /// Single-file numerics: `nat` (the project default, `true`) or
    /// `overflow-wrap` (`false`). Tests of the BitVec lowering flip it off.
    pub single_file_nat: bool,
}

impl Default for LeanBackend {
    fn default() -> Self {
        LeanBackend {
            lean_toolchain: DEFAULT_LEAN_TOOLCHAIN.to_string(),
            include_prelude: true,
            single_file_nat: true,
        }
    }
}

impl LeanBackend {
    fn single_file_profile(&self) -> LeanProfile {
        set_use_predictable_profile(false);
        set_use_overflow_panic(false);
        set_use_nat_numerics(self.single_file_nat);
        set_use_sha256_concrete(false);
        if self.single_file_nat {
            LeanProfile::SINGLE_FILE
        } else {
            LeanProfile::DEFAULT
        }
    }

    /// Generate the contents of `lakefile.toml`. P0 keeps this minimal
    /// (single library `Cambrian`, no Mathlib) — P1+ revisits it when
    /// the Prelude starts depending on Mathlib.
    fn gen_lakefile_toml(&self) -> String {
        // Lake supports both `lakefile.lean` and `lakefile.toml`. We use
        // `.toml` because it is purely declarative and doesn't need a
        // Lean parser to round-trip.
        let mut s = String::new();
        s.push_str("# Auto-generated by cambrian-transpiler — Lean target (P0).\n");
        s.push_str("# Bumping any field here is a transpiler PR.\n\n");
        s.push_str("name = \"cambrian-generated\"\n");
        s.push_str("defaultTargets = [\"Cambrian\"]\n\n");
        s.push_str("[[lean_lib]]\n");
        s.push_str("name = \"Cambrian\"\n");
        s
    }

    fn gen_lean_toolchain(&self) -> String {
        // `lean-toolchain` is a single-line file; trailing newline is
        // standard.
        let mut s = String::with_capacity(self.lean_toolchain.len() + 1);
        s.push_str(&self.lean_toolchain);
        s.push('\n');
        s
    }

    /// Generate the `Cambrian.lean` library-root file that re-imports
    /// the prelude and every generated entity. Lake resolves a
    /// `[[lean_lib]] name = "Cambrian"` declaration by looking for
    /// either `Cambrian.lean` or per-module roots; we use the former
    /// so adding new entities only requires regenerating this file.
    fn gen_lean_root(&self, program: &Program, profile: LeanProfile) -> String {
        let mut s = String::new();
        s.push_str("-- Auto-generated by cambrian-transpiler. Do not edit.\n");
        s.push_str("-- Library root: re-imports the vendored prelude and every\n");
        s.push_str("-- generated entity so `lake build` builds the full project.\n");
        s.push_str("import Cambrian.Prelude\n");
        if self::core::pure::program_needs_pure_import(program) {
            s.push_str("import Cambrian.Generated.Pure\n");
        }
        for entity in &program.entities {
            s.push_str(&format!("import Cambrian.Generated.{}\n", entity_module(&entity.name)));
        }
        s.push_str("import Cambrian.Generated.World\n");
        if !gen_extern_module(program, profile).is_empty() {
            s.push_str("import Cambrian.Generated.Extern\n");
        }
        if !profile.predictable && !evm::host::host_sites(program).fields.is_empty() {
            s.push_str("import Cambrian.Generated.Host\n");
        }
        if !gen_dispatch_module(program, profile).is_empty() {
            s.push_str("import Cambrian.Generated.Dispatch\n");
        }
        for entity in &program.entities {
            if !entity.routes.is_empty() {
                s.push_str(&format!(
                    "import Cambrian.Generated.{}Routes\n",
                    entity_module(&entity.name)
                ));
            }
        }
        // Under the predictable profile each `<E>Spec` imports a hermetic
        // `<E>Statements` sidecar (the lifted theorem types); register it in
        // the library root ahead of its Spec, exactly as every other generated
        // module is registered. Legacy stays byte-identical (no sidecar).
        let predictable = profile.predictable;
        for entity in &program.entities {
            if entity_has_specs(program, entity) {
                if predictable {
                    s.push_str(&format!(
                        "import Cambrian.Generated.{}Statements\n",
                        entity_module(&entity.name)
                    ));
                }
                s.push_str(&format!("import Cambrian.Generated.{}Spec\n", entity_module(&entity.name)));
            }
        }
        s
    }
}

impl OutputBackend for LeanBackend {
    fn gen_program(&self, program: &Program) -> String {
        // Single-file mode has no `project.yaml`: a fixed profile with proof
        // helpers on, `nat` numerics, and the default emission.
        let profile = self.single_file_profile();
        let erased = core::pure::resolve_library_refs(program).into_owned();
        let program = &erased;
        checked::set_typed_program(program);
        core::map_analysis::set_spec_iterated_maps((!profile.predictable).then_some(program));
        checked::set_failing_pures(program, profile.nat_numerics, profile.overflow_panic, profile.predictable);
        set_entity_modules(program, false, &[]);
        let fixed = generated_fixed_modules(program, profile);
        set_entity_modules(program, false, &fixed);
        // Single-file mode: emit just the (first) entity's Lean file.
        // The Lake scaffolding is produced via `extra_files` so that
        // single-file callers still get a buildable project.
        program
            .entities
            .first()
            .map(|e| gen_entity(program, e, profile))
            .unwrap_or_default()
    }

    fn file_extension(&self) -> &str {
        "lean"
    }

    fn file_name_for_entity(&self, entity_name: &str) -> String {
        format!("Cambrian/Generated/{}.lean", entity_module(entity_name))
    }

    fn extra_files(&self, program: &Program, _entity_name: &str) -> Vec<(String, String)> {
        set_use_predictable_profile(false);
        let resolved = core::pure::resolve_library_refs(program);
        let program = &*resolved;
        // Single-file mode has no `project.yaml`: a fixed profile with proof
        // helpers on, `nat` numerics, and the default emission.
        let profile = self.single_file_profile();
        checked::set_typed_program(program);
        core::map_analysis::set_spec_iterated_maps((!profile.predictable).then_some(program));
        checked::set_failing_pures(program, profile.nat_numerics, profile.overflow_panic, profile.predictable);
        set_entity_modules(program, false, &[]);
        let fixed = generated_fixed_modules(program, profile);
        set_entity_modules(program, false, &fixed);
        let mut files = vec![
            ("lakefile.toml".to_string(), self.gen_lakefile_toml()),
            ("lean-toolchain".to_string(), self.gen_lean_toolchain()),
            (
                "Cambrian.lean".to_string(),
                self.gen_lean_root(program, profile),
            ),
        ];
        if self.include_prelude {
            files.push((
                "Cambrian/SimpAttrs.lean".to_string(),
                emit_support_lean(SIMP_ATTRS_LEAN),
            ));
            // Single-file mode has no project config: keep the opaque
            // (FV-sound) intrinsics and emit no plausible sidecar.
            files.extend(emit_prelude_files(
                /* exec */ false, /* predictable */ false,
            ));
        }
        if let Some(pure) = gen_pure_module(program, profile) {
            files.push(("Cambrian/Generated/Pure.lean".to_string(), pure));
        }
        files.push((
            "Cambrian/Generated/World.lean".to_string(),
            gen_world_module(program, profile),
        ));
        let extern_mod = gen_extern_module(program, profile);
        if !extern_mod.is_empty() {
            files.push(("Cambrian/Generated/Extern.lean".to_string(), extern_mod));
        }
        let dispatch_mod = gen_dispatch_module(program, profile);
        if !dispatch_mod.is_empty() {
            files.push(("Cambrian/Generated/Dispatch.lean".to_string(), dispatch_mod));
        }
        let host_mod = evm::host::gen_host_module(program, profile, None);
        if !host_mod.is_empty() {
            files.push(("Cambrian/Generated/Host.lean".to_string(), host_mod));
        }
        for entity in &program.entities {
            files.push((
                format!("Cambrian/Generated/{}.lean", entity_module(&entity.name)),
                gen_entity(program, entity, profile),
            ));
        }
        files.extend(gen_all_routes_files(program, profile));
        for entity in &program.entities {
            if let Some(spec) = gen_spec_module(program, entity, profile) {
                // Statements sidecar (predictable profile only; single-file mode is
                // always legacy, so this stays `None` here) precedes its Spec.
                if let Some(stmts) = spec.statements {
                    files.push((
                        format!("Cambrian/Generated/{}Statements.lean", entity_module(&entity.name)),
                        stmts,
                    ));
                }
                files.push((
                    format!("Cambrian/Generated/{}Spec.lean", entity_module(&entity.name)),
                    spec.spec,
                ));
            }
        }
        files
    }

    fn target_description(&self) -> &str {
        "Lean 4"
    }

    fn gen_project(&self, project: &Project) -> Vec<(String, String)> {
        let profile = LeanProfile::from_config(&project.config);
        // Library symbols are spelled while resolving, under the run's profile.
        set_use_predictable_profile(profile.predictable);
        let mut merged = core::pure::resolve_library_refs(&project.merged).into_owned();
        // The predictable profile (frozen, R1) prints specifications on the
        // legacy printer, which recognises a peer only as a bare name.
        if profile.predictable {
            crate::ast::erase_spec_address_casts(&mut merged);
        }
        set_use_predictable_profile(profile.predictable);
        set_use_overflow_panic(profile.overflow_panic);
        set_use_nat_numerics(profile.nat_numerics);
        let sha256_concrete = lean_use_sha256_concrete(&project.config) && !profile.predictable;
        set_use_sha256_concrete(sha256_concrete);
        checked::set_typed_program(&merged);
        core::map_analysis::set_spec_iterated_maps((!profile.predictable).then_some(&merged));
        checked::set_failing_pures(&merged, profile.nat_numerics, profile.overflow_panic, profile.predictable);
        set_entity_modules(&merged, profile.predictable, &[]);
        let fixed = generated_fixed_modules(&merged, profile);
        set_entity_modules(&merged, profile.predictable, &fixed);
        #[cfg(feature = "plausible")]
        let emit_overlay = evm::plausible::lean_emit_plausible_overlay(&project.config);
        let mut all_files = vec![
            ("lakefile.toml".to_string(), self.gen_lakefile_toml()),
            ("lean-toolchain".to_string(), self.gen_lean_toolchain()),
            (
                "Cambrian.lean".to_string(),
                self.gen_lean_root(&merged, profile),
            ),
        ];
        if self.include_prelude {
            all_files.push((
                "Cambrian/SimpAttrs.lean".to_string(),
                emit_support_lean(SIMP_ATTRS_LEAN),
            ));
            // The *main* Evm module honours `lean.intrinsics` (default opaque,
            // so `lake build` in the generated tree stays FV-sound).
            let exec = lean_use_executable_intrinsics(&project.config);
            all_files.extend(emit_prelude_files(exec, profile.predictable));
            if sha256_concrete {
                add_sha256_module(&mut all_files);
            }
            // Backward-compat executable-intrinsics sidecar for the legacy
            // sync-based overlays. When the self-contained overlay is emitted
            // it carries its own copy, so the bare sidecar is skipped to avoid
            // a stray module in the overlay directory.
            #[cfg(feature = "plausible")]
            if !emit_overlay {
                all_files.push((
                    "plausible/Evm.lean".to_string(),
                    evm_executable_for_profile(profile.predictable),
                ));
            }
        }
        if let Some(pure) = gen_pure_module(&merged, profile) {
            all_files.push(("Cambrian/Generated/Pure.lean".to_string(), pure));
        }
        all_files.push((
            "Cambrian/Generated/World.lean".to_string(),
            gen_world_module(&merged, profile),
        ));
        let extern_mod = gen_extern_module(&merged, profile);
        if !extern_mod.is_empty() {
            all_files.push(("Cambrian/Generated/Extern.lean".to_string(), extern_mod));
        }
        let dispatch_mod = gen_dispatch_module(&merged, profile);
        if !dispatch_mod.is_empty() {
            all_files.push(("Cambrian/Generated/Dispatch.lean".to_string(), dispatch_mod));
        }
        let host_mod = evm::host::gen_host_module(&merged, profile, project.config.resolved_lean().external_calls.as_ref());
        if !host_mod.is_empty() {
            all_files.push(("Cambrian/Generated/Host.lean".to_string(), host_mod));
        }
        for entity in &merged.entities {
            all_files.push((
                format!("Cambrian/Generated/{}.lean", entity_module(&entity.name)),
                gen_entity(&merged, entity, profile),
            ));
        }
        all_files.extend(gen_all_routes_files(&merged, profile));
        for entity in &merged.entities {
            if let Some(spec) = gen_spec_module(&merged, entity, profile) {
                // Statements sidecar (predictable profile) must precede the Spec
                // file that imports it in module order.
                if let Some(stmts) = spec.statements {
                    all_files.push((
                        format!("Cambrian/Generated/{}Statements.lean", entity_module(&entity.name)),
                        stmts,
                    ));
                }
                all_files.push((
                    format!("Cambrian/Generated/{}Spec.lean", entity_module(&entity.name)),
                    spec.spec,
                ));
            }
        }
        // Per-property `fuzz` sampling-range sidecar (never leaked into the
        // theorems themselves).
        #[cfg(feature = "plausible")]
        if let Some(bounds) = evm::bounds::gen_plausible_bounds_json(&merged, profile) {
            all_files.push(("plausible-bounds.json".to_string(), bounds));
        }
        // Self-contained runnable Plausible overlay (single source of truth for
        // the examples, SMAFD's pre-hook, and CI). Built from the FV tree above
        // with the executable-intrinsic prelude swapped in.
        #[cfg(feature = "plausible")]
        if emit_overlay {
            let overlay =
                evm::plausible::gen_plausible_overlay(project, &all_files, self.gen_lean_toolchain());
            all_files.extend(overlay);
        }
        all_files
    }
}

#[cfg(test)]
mod emitted_support_license_tests {
    use super::*;

    #[test]
    fn strip_drops_leading_copyright_and_spdx() {
        let src = "-- Copyright (C) 2025-2026 The Cambrian Authors\n-- SPDX-License-Identifier: GPL-3.0-only\n\nimport Foo\n";
        assert_eq!(strip_repo_license_header(src), "import Foo\n");
    }

    #[test]
    fn emit_support_lean_is_unlicensed_not_gpl() {
        let out = emit_support_lean(CORE_LEAN);
        assert!(
            out.starts_with(EMITTED_SUPPORT_SPDX),
            "emitted Core must start with UNLICENSED SPDX:\n{out}"
        );
        assert!(
            !out.contains("GPL-3.0-only"),
            "emitted Core must not carry the repo GPL identifier:\n{}",
            &out[..out.len().min(400)]
        );
        assert!(
            !out.contains("Copyright (C)"),
            "emitted Core must not carry the repo copyright line:\n{}",
            &out[..out.len().min(400)]
        );
        assert!(out.contains("namespace Cambrian"));
    }

    #[test]
    fn executable_evm_splice_does_not_reintroduce_gpl() {
        let out = evm_executable();
        assert!(out.starts_with(EMITTED_SUPPORT_SPDX));
        assert!(!out.contains("GPL-3.0-only"), "{out}");
        assert!(out.contains(INTRINSICS_BEGIN));
        assert!(out.contains(INTRINSICS_END));
    }
}
