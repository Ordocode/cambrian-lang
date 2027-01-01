-- SPDX-License-Identifier: UNLICENSED
import Cambrian.Core

/-
Cambrian.Evm — EVM-domain prelude (MsgCtx / BlockEnv / WorldState / crypto),
hermetically vendored from `cambrian-transpiler`.

Bumping this file is a transpiler PR: the transpiler copies it (or an
executable-intrinsic splice of it) into every generated Lean project
under `Cambrian/Evm.lean`. Declaration names stay under
`namespace Cambrian` (`Cambrian.MsgCtx`, `Cambrian.WorldState`, …) —
digest-neutral for PoP; only the file layout changes.

Generated modules keep `import Cambrian.Prelude`; the facade re-exports
this module alongside `Cambrian.Core`.
-/

namespace Cambrian

/-! ## Call-frame stub (P1.6 → P3)

The stub fields are stable so P1 routes can be written once and not
re-signed when P3 swaps in the real `WorldState` plumbing. -/

/-- The incoming message. `timestamp` is when the message was created
(`msg::timestamp`); the current time is the World's block (`sys::now`). In
the EVM domain a call runs in the transaction that made it, so every route
starts by setting `timestamp` to the block time (P9, C42). `origin` is the
transaction origin (`sys::origin`). `depth` is the message's call depth:
a top-level message has depth `0`, a message a route sends has its route's
depth plus one (P9 call log). -/
structure MsgCtx where
  sender    : Address
  value     : U256
  timestamp : U256
  origin    : Address
  depth     : Nat := 0
  deriving Repr

namespace MsgCtx
  /-- Neutral default useful in tests/specs. Not a meaningful value. -/
  def default : MsgCtx :=
    { sender    := 0#160
      value     := 0#256
      timestamp := 0#256
      origin    := 0#160
      depth     := 0 }

  /-- Override the message sender. P2 spec emitter uses the open form
  `{ ctx with sender := … }` for goal-readability; this helper exists
  so user proofs can `simp` over a single named def instead of a
  record-update term. -/
  def withSender (ctx : MsgCtx) (a : Address) : MsgCtx :=
    { ctx with sender := a }

  /-- Override the message value (native asset attached to the call). -/
  def withValue (ctx : MsgCtx) (v : U256) : MsgCtx :=
    { ctx with value := v }

  /-- Override the message's creation time. -/
  def withTimestamp (ctx : MsgCtx) (t : U256) : MsgCtx :=
    { ctx with timestamp := t }
end MsgCtx

/-- Big-endian packed bytes of `value` modulo `2^(8 * bytes)`. No ABI offsets,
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

-- CAMBRIAN:INTRINSICS:BEGIN
-- Everything between this marker and CAMBRIAN:INTRINSICS:END is the
-- *opaque* model of the EVM crypto intrinsics. The transpiler swaps this
-- whole region for `Cambrian/IntrinsicsExec.lean` (computable, deterministic
-- reference models) when emitting the plausible-testing prelude variant; the
-- FV prelude keeps the opaque block below. Keep the two variants in sync:
-- same names, arities, and result types.
/-! ## EVM intrinsics (axiomatised — opaque models, no executable body)

The Cambrian source surfaces a handful of EVM-native primitives —
`evm::keccak256`, `evm::keccak256Packed`, `evm::ecrecover`, and the
target-agnostic `hashOf(...)` (lowers to `keccak256(abi.encode(...))`
on EVM). Implementing them faithfully in Lean would pull in a full
Keccak / secp256k1 model, which is out of scope.

We instead expose them as **opaque** functions with the right type
signature. Downstream proofs can stipulate properties (`hashOf`
injective on equal inputs, `keccak256` collision-resistant, etc.)
via `axiom` declarations layered on top of these. None are asserted
here so the prelude stays minimal. -/

/-- `evm::keccak256(bytes)`. Opaque 256-bit hash. -/
opaque keccak256 (bs : ByteArray) : U256

/-- `evm::keccak256Packed` family. Solidity's
`keccak256(abi.encodePacked(a, b, c, …))` — concatenates the
abi-encoded chunks before hashing. Modelled as one opaque function
per call-site arity, polymorphic in the chunk types so the caller
can pass bytes, addresses, or `U256`s without pre-encoding. -/
opaque keccak256Packed1 {α       : Type} (a : α)                               : U256
opaque keccak256Packed2 {α β     : Type} (a : α) (b : β)                       : U256
opaque keccak256Packed3 {α β γ   : Type} (a : α) (b : β) (c : γ)               : U256
opaque keccak256Packed4 {α β γ δ : Type} (a : α) (b : β) (c : γ) (d : δ)       : U256

/-- `evm::ecrecover(digest, v, r, s)`. Recovers a 160-bit signer
address from an EIP-191 / EIP-712 digest and a secp256k1 signature
`(v, r, s)`. Opaque — the source contract calls this and compares the
result against a stored address; Lean callers do the same. -/
opaque ecrecover (digest : U256) (v : BitVec 8) (r s : U256) : Address

/-- Polymorphic `hashOf` family. Cambrian's `hashOf(a₁, …, aₙ)` lowers
to keccak256(abi.encode(a₁, …, aₙ)) on EVM; we model each arity as
its own opaque function, polymorphic in the argument types so the
call site doesn't need pre-widening. -/
opaque hashOf2 {α β       : Type} (a : α) (b : β)                                   : U256
opaque hashOf3 {α β γ     : Type} (a : α) (b : β) (c : γ)                           : U256
opaque hashOf4 {α β γ δ   : Type} (a : α) (b : β) (c : γ) (d : δ)                   : U256
opaque hashOf5 {α β γ δ ε : Type} (a : α) (b : β) (c : γ) (d : δ) (e : ε)           : U256
opaque hashOf6 {α β γ δ ε ζ : Type} (a : α) (b : β) (c : γ) (d : δ) (e : ε) (f : ζ) : U256

/-- Digest of an entity's full ordered identity fields. This is an abstract
hash, not an injective function or the EVM ABI/CREATE2 encoding. -/
opaque identitySalt (entityName : String) (fields : List Nat) : BitVec 256

/-- Keccak-256 over exact bytes. Opaque: equal inputs give equal results by
congruence; no injectivity or cryptographic equation is assumed. -/
opaque keccakBytes (bytes : Bytes) : U256

/-- SHA-256 over exact packed bytes. Opaque in every prelude variant. -/
opaque sha256PackedHost (bytes : Bytes) : U256

/-- Deterministic-address derivation (`CREATE2`). Opaque because a
fully-faithful Keccak implementation in Lean is out of scope for P3.
No injectivity is asserted: the identity space is wider than 160 bits,
so an injectivity axiom proves `False`. For the same reason
`<Entity>.addressCollisionFree` is false whenever the entity's identities do
not fit in 160 bits, and a theorem that assumes it holds vacuously. Proofs that
need distinct instance addresses assume that the specific addresses they compare
are distinct (`E.address id₁ ≠ F.address id₂`).

The transpiler generates a per-entity `<Entity>.address (id : Identity)`
wrapper that picks the appropriate deployer / salt / initCodeHash for
that entity. -/
opaque create2Address (deployer : Address) (salt : BitVec 256)
    (initCodeHash : BitVec 256) : Address

-- No `create2Address` injectivity axiom (LEAN-ADDR-02, audit review R2):
-- `Cambrian.Generated.<E>` emits `addressCollisionFree : Prop` instead.
-- CAMBRIAN:INTRINSICS:END

/-- `a ≠ b` as a premise of a generated statement: an instance's CREATE2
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

/-! ## EVM blockchain model (P3)

Abstract semantic model of the EVM execution environment. Hand-rolled
(no `EVMYul` / `EvmYul` dependency); no gas, no opcodes, no bytecode.
Atomic `WorldState → WorldState` transitions: every `~>` collapses into
one step. Cambrian's phase boundaries already give us all the
intermediate-state observability we need; "no reentrancy" properties
are stated as *phase-level invariants* instead of cross-call traces.

The carrier is **polymorphic in the program's storage shape** and
**event-log element type** — the transpiler generates a
`Cambrian.Generated.Storage` record with one field per declared
entity, a `Cambrian.Generated.Event` inductive with one constructor
per declared `event`, and the generated `World` is
`Cambrian.WorldState Cambrian.Generated.Storage Cambrian.Generated.Event`. -/

/-- Per-block environment. Promoted from `MsgCtx` because it must be
mutable across calls — `advanceTime(...)` writes through to
`World.block.timestamp`, where multiple route invocations can witness
the updated value. -/
structure BlockEnv where
  timestamp : U256
  number    : U256
  chainId   : U256
  deriving Repr

namespace BlockEnv
  /-- Neutral default. `chainId` defaults to `1` (mainnet) rather than
  `0` because `chainId = 0` is reserved / invalid on most EVM chains
  and downstream `expect` assertions tend to compare it. -/
  def default : BlockEnv :=
    { timestamp := 0#256
      number    := 0#256
      chainId   := 1#256 }

  /-- Advance the block timestamp by a delta. Used by `World.advanceTime`. -/
  def advanceTime (b : BlockEnv) (d : U256) : BlockEnv :=
    { b with timestamp := b.timestamp + d }
end BlockEnv

/-- One outgoing call in the ghost call log (P9): made by a route running a
message of depth `depth`, from `source` to `target`, carrying `value`. `kind`
is the program's `Call`: a message with its arguments, a raw transfer, or a
deploy with its identity and constructor arguments. -/
structure CallEntry (K : Type) where
  depth  : Nat
  source : Address
  target : Address
  value  : U256
  kind   : K

/-- World state, parameterized by the per-program storage carrier `S`,
event-log element type `Ev` and call-log kind `K`. The generated
`Cambrian.Generated.World` is `Cambrian.WorldState Cambrian.Generated.Storage
Cambrian.Generated.Event Cambrian.Generated.Call`.

`balances` is a total function `Address → U256` (no `Repr` instance —
proofs `case` on the underlying function pointwise).

`events` is the **ghost event log**: an append-ordered list of the
events emitted by `emit` actions across the call. It has no
operational effect (it never feeds back into route logic); it exists
so specs can assert *which* events a route emits and with what
payloads.

`calls` is the **ghost call log**, likewise append-only and without
operational effect: every send, capture, raw transfer and deploy appends
one entry before it runs, so `expect effects` can name a call's direct
outgoing calls exactly. -/
structure WorldState (S : Type) (Ev : Type) (K : Type) where
  storage  : S
  balances : Address → U256
  block    : BlockEnv
  events   : List Ev
  calls    : List (CallEntry K)

/-- Failure modes for `WorldState.transfer`. -/
inductive TransferError where
  | insufficientBalance
  deriving Repr, DecidableEq

namespace WorldState
  /-- Pure ledger update: move `v` from `src` to `dst`. Atomic — no
  reentrancy semantics. Fails on insufficient balance. Self-transfer is
  a no-op on the ledger (EVM permits it; `receive` / `fallback` run via
  the `WorldState.call` path — W2-BC-02). -/
  def transfer {S Ev K : Type} (w : WorldState S Ev K) (src dst : Address) (v : U256)
      : Except TransferError (WorldState S Ev K) :=
    if w.balances src < v then
      .error TransferError.insufficientBalance
    else if src = dst then
      .ok w
    else
      .ok { w with
        balances := fun a =>
          if a = src then w.balances a - v
          else if a = dst then w.balances a + v
          else w.balances a }

  /-- Read a balance. Convenience wrapper so generated code can stay
  high-level. -/
  def balanceOf {S Ev K : Type} (w : WorldState S Ev K) (a : Address) : U256 :=
    w.balances a

  /-- Advance the world's block timestamp. Wraps `BlockEnv.advanceTime`
  so generated invariant `step` arms can write through to the world. -/
  def advanceTime {S Ev K : Type} (w : WorldState S Ev K) (d : U256) : WorldState S Ev K :=
    { w with block := w.block.advanceTime d }

  /-- Append `e` to the ghost event log. `emit Name(args)` lowers to a
  call to this helper; the log preserves emission order (oldest first). -/
  def emit {S Ev K : Type} (w : WorldState S Ev K) (e : Ev) : WorldState S Ev K :=
    { w with events := w.events ++ [e] }

  /-- Append `e` to the ghost call log. In `cambrian_route_simp`, with the
  route bodies that call it, so a spec's `simp` sees through it. -/
  @[cambrian_route_simp] def logCall {S Ev K : Type} (w : WorldState S Ev K) (e : CallEntry K) : WorldState S Ev K :=
    { w with calls := w.calls ++ [e] }

  /-- The direct calls of a route run: the entries appended at message depth
  `d` after the log held `n` entries. -/
  @[cambrian_route_simp] def directCalls {S Ev K : Type} (w : WorldState S Ev K) (n d : Nat) : List (CallEntry K) :=
    (w.calls.drop n).filter (fun e => e.depth == d)

  /-- `w'` extends `w`'s ghost logs: it appends calls made at depth `d` or
  deeper, and events. A call outside the program can do no more to them, under
  any summary (P9-3): its own calls run one level deeper than the caller's. -/
  def AppendsTo {S Ev K : Type} (w w' : WorldState S Ev K) (d : Nat) : Prop :=
    (∃ more, w'.calls = w.calls ++ more ∧ ∀ e ∈ more, d ≤ e.depth) ∧
    ∃ evs, w'.events = w.events ++ evs

  /-- Parameters for a typed cross-contract call (value transfer before
  the callee route runs). -/
  structure CallParams where
    to    : Address
    /-- Source address (`from` is reserved in Lean 4). -/
    src   : Address
    value : U256

  /-- Map ledger transfer failures to route throw codes (W2-BC-01). -/
  def transferThrowCode (e : TransferError) : ThrowCode :=
    match e with
    | .insufficientBalance => ThrowCode.ofNat 90003

  /-- Run `body` after optionally moving `params.value` from `params.src`
  to `params.to`. When `value` is zero, skips the transfer. Transfer
  failures abort before `body` (1:1 EVM — no best-effort credit). -/
  def call {S Ev K : Type} {α : Type}
      (w : WorldState S Ev K) (params : CallParams)
      (body : WorldState S Ev K → Except ThrowCode (WorldState S Ev K × α))
      : Except ThrowCode (WorldState S Ev K × α) :=
    if params.value = 0#256 then
      body w
    else match transfer w params.src params.to params.value with
      | .ok w' => body w'
      | .error e => .error (transferThrowCode e)
end WorldState

/-- An element of an `expect effects [...]` list (P9). -/
inductive Effect (K : Type) where
  /-- `..`: any run of calls, including none. -/
  | anyRun
  /-- `~> dest`: any call to `dest`. -/
  | to (target : Address)
  /-- `~> dest` in a program that deploys: a call to `dest` other than the deploy of `dest`. -/
  | call (target : Address) (isDeploy : K → Bool)
  /-- `m(args) ~> dest`: a call to `dest` carrying the message `m(args)`. -/
  | msg (target : Address) (kind : K)
  /-- `deploy E(args)`: the deploy of `E` with these arguments. -/
  | deploy (kind : K)

/-- `Effect.Matches ps es`: the calls `es` are, in order and count, the ones
the list `ps` names; `anyRun` takes any run of them. The same meaning as the
Foundry harness gives `expect effects`. -/
@[cambrian_route_simp] def Effect.Matches {K : Type} : List (Effect K) → List (CallEntry K) → Prop
  | [], es => es = []
  | .anyRun :: ps, [] => Effect.Matches ps []
  | .anyRun :: ps, e :: es => Effect.Matches ps (e :: es) ∨ Effect.Matches (.anyRun :: ps) es
  | .to a :: ps, e :: es => e.target = a ∧ Effect.Matches ps es
  | .call a d :: ps, e :: es => e.target = a ∧ d e.kind = false ∧ Effect.Matches ps es
  | .msg a k :: ps, e :: es => e.target = a ∧ e.kind = k ∧ Effect.Matches ps es
  | .deploy k :: ps, e :: es => e.kind = k ∧ Effect.Matches ps es
  | _ :: _, [] => False
termination_by ps es => ps.length + es.length

end Cambrian
