# Cambrian Language Reference

Syntax, types, routes, tests, EVM/Lean lowering, and the validation-rule appendix.

## Overview

Cambrian is a stateful, message-based language for smart contract development.
This tree transpiles `.cam` to **Solidity on the EVM** (`--target evm`) and to
a **Lean 4 Lake project** (`--target lean`).

Constructs of other platforms (the `gosh::` namespace, bounce handling,
TVM-only `msg::` / `sys::` fields) are not part of this reference; the
validator rejects or warns about them on EVM and Lean (see the E-rules in
the [Validation Rule Reference](#validation-rule-reference)).

Key principles:
- **Member-centric state** — each state variable owns its transformation logic
- **Temporal operators** — `x` (before) and `^x` (after transformation) for state referencing
- **Pure functions** — side-effect-free computation, separately testable
- **Message-based routing** — incoming messages trigger state transitions and outgoing messages
- **Formal verification ready** — deterministic, no implicit side effects

## Program Structure

A `.cam` file contains top-level declarations in any order:

```cambrian
// Top-level type aliases
type Amount = U256
type TokenId = u64

// Top-level records (shared across entities)
record Pool {
    token_a: address,
    reserve: Amount
}

// Top-level enums (shared across entities)
enum Status { Active, Paused }

// Pure functions (no state access)
pure fn max(a: u64, b: u64) -> u64 {
    if a >= b { a } else { b }
}

// Entity declarations (one or more)
entity MyContract {
    // ... entity body ...
}
```

### Imports

Cambrian has two unrelated `import`-style constructs. Both share a small
surface but serve distinct purposes:

#### Namespace import (`use <ns>`)

The Cambrian **standard library** lives under `std::` (always in scope —
see [STDLIB.md](STDLIB.md)). `evm::` and `msg::` / `sys::` are always in
scope too, so EVM and Lean programs need no `use` line. `use <ns>` exists
for platform namespaces of other targets; an unknown namespace is rejected
(**V21**) and a repeated `use` warns (**W4**).

#### Multi-file `import "./path.cam"`

Cross-file sharing of Cambrian declarations is enabled by a top-level
`import` directive whose argument is a string literal:

```cambrian
// mathlib.cam — a "library file": only declarations, no entities.
pure fn min(a: U256, b: U256) -> U256 { if a < b { a } else { b } }
pure fn max(a: U256, b: U256) -> U256 { if a > b { a } else { b } }

library SafeMath {
    pure fn add(a: U256, b: U256) -> U256 { a + b }
}
```

```cambrian
// Vault.cam — the entity file that consumes the library.
import "./mathlib.cam"

using SafeMath for U256;

entity Vault {
    routes {
        deposit(amount: U256) => []
    }
    m_balance: U256 { in deposit(amount) => m_balance.add(amount) }
}
```

**Semantics:**

- Paths are resolved relative to the importing `.cam` file (not the
  project root). Both forward and backslashes are accepted; the loader
  canonicalises before deduplication.
- Imports are transitive: `A.cam` imports `B.cam` imports `C.cam` ⇒ all
  three are merged into the final `Program`.
- Each file is loaded once (by canonical path), so import cycles are
  allowed: `a.cam` and `b.cam` may import each other and their
  declarations are merged a single time.
- Importable items: `pure fn`, `record`, `enum`, `type`, `const`,
  `event`, `error`, `extern entity`, `library`, `using ... for ...;`,
  and other `import`s.
- **Not** importable: `entity`, `test`, `fuzz`, `invariant`. These remain
  project-owned to prevent silent multi-deployment. **F4** rejects any
  occurrence of an entity/test/fuzz/invariant in a file that's reached
  via `import` or listed under `imports:` in `project.yaml`.
- Duplicate-name conflicts across files reuse the existing
  `merge_programs` HashSet checks (same diagnostic as conflicts inside
  one file). `imports:` does **not** namespace: pulled declarations
  share the program-scope name set (`W9` / duplicate-decl errors stay
  the collision guard).
- A repeated `import` of the same file is deduplicated silently.
- The CLI single-file mode (no `project.yaml`) walks imports starting
  from the entry `.cam`. The `project.yaml`-driven mode still works as
  before — `sources:` lists the *entry points*; transitive imports are
  picked up automatically and need not be enumerated.
- Optional `library_paths:` is a list of search roots (env-expanded
  `${VAR}`, then absolute or yaml-relative). There is **no** built-in
  default root. Optional `imports:` lists library-tier files loaded as
  imported (F4): each spec is tried against the yaml directory first,
  then each root. **F5** fires when a yaml `imports:` entry — or a
  bare (non-`./` / `../`) in-language `import "…"` — hits no root;
  the diagnostic names the paths probed. An explicit `./` / `../`
  miss stays an IO error and does not search `library_paths`. Unset
  `${VAR}` is left literal so it cannot collapse to the project
  directory.

See `examples/uniswap-v2/shared.cam` (extracted helpers, imported by
`UniswapV2Pair.cam`) and `cambrian-transpiler/tests/test_import.rs` for
the full coverage matrix.

## Types

### Primitive Types

| Type | Description | Solidity |
|------|-------------|----------|
| `bool` | Boolean | `bool` |
| `u8`, `u16`, `u32`, `u64`, `u128` | Unsigned integers | `uint8` … `uint128` |
| `i8`, `i16`, `i32`, `i64`, `i128`, `i256` | Signed integers (`int256` is the Solidity spelling of `i256`) | `int8` … `int256` |
|   *(EVM)* | Narrow integers survive into Solidity at their declared widths (`uint8`/`uint16`/...) — structs and storage members pack the same way as hand-written Solidity. A value is never narrowed implicitly: storing a wider integer (a `U256` context field such as `msg::value` or `sys::timestamp`, a wider operand) into a narrower slot is **Y01** and needs an explicit, checked `as uN`. ||
| `usize` | Unsigned size | `uint256` |
| `String` | UTF-8 string | `string` |
| `address` | Account address | `address` |
| `bytes` | Byte sequence | `bytes` |
| `U256` | 256-bit unsigned | `uint256` |
| `uint256` | Alias for U256 | `uint256` |
| `pubkey` | 256-bit public key | `bytes32` |

### Generic Types

```text
Vec<u64>                    // Dynamic array
HashMap<address, u64>       // Key-value mapping
Option<u64>                 // Optional value
Address<MyEntity>           // Typed address — required for named message sends
```

### Typed Addresses (`Address<Entity>`)

`Address<Entity>` is a typed wrapper around `address` that carries compile-time information about the target contract type. Named messages can only be sent to typed addresses — sending a named message to a plain `address` is a validation error (V23). For plain value transfers (`~>`), untyped `address` is sufficient.

```cambrian
m_root: Address<RootToken> {}     // typed — can send named messages
m_backup: address {}              // untyped — only plain transfers allowed

macro walletAddr(owner: address) -> Address<TokenWallet> = {
    TokenWallet.address(owner)
}
```

An `Address<E>` widens to `address` implicitly wherever an `address` is expected (a
`pure fn` or route argument, a `return`, a comparison). The other direction is not
implicit: an `address` where an `Address<E>` is expected is **Y01**; build a typed address
with `E.address(…)` / `addressOf(…)` instead.

An entity's address converts to an `extern entity` interface address only by an explicit
cast, `tok as Address<VaultAsset>`, and only when the entity provides every route of the
interface with the same name, parameter types, return type and `view`ness (a `pure` route
counts as `view`). Otherwise the cast is **Y03**, naming the missing or mismatched route.
The value is the same address; a send through it calls the interface
(`balanceOf(a) ~> (tok as Address<VaultAsset>)`). Addresses of two entities, or of an
interface and an entity, never convert. Write `Address<` without a space: it is one token.

### Tuple Types

```cambrian
(u64, u64, bool)            // Tuple of three elements
```

### Type Aliases

```cambrian
type Amount = U256           // Top-level
type TokenId = u64           // or inside entity
```

## Literals

### Numbers

```text
42                          // Integer
1_000_000                   // Underscore separators (ignored)
0xFF                        // Hexadecimal
0b101010                    // Binary
0b1111_0000                 // Binary with underscores
```

**Width limits (parse time):**

| Form | Max value | Overflow behavior |
| --- | --- | --- |
| Decimal `42`, `1_000_000` | `U256::MAX` (256 bits) | Structured parse error above max (not panic) |
| Binary `0b…` | **256 bits** | Structured parse error above max |
| Hex `0x…` | **256 bits** (up to 64 hex digits) | Structured parse error above max |

All integer literal forms lower to a single canonical `IntLiteral(U256)` in the AST.

**Canonical `U256::MAX` in spec** (`property` / `invariant` / `const` / `fuzz` bounds):

```cambrian
U256::MAX
// alias: uint256::MAX

// equivalent spellings (prefer U256::MAX):
115792089237316195423570985008687907853269984665640564039457584007913129639935
0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF
```

**Fuzz / bound examples:**

```cambrian
fuzz { amount in 0..U256::MAX }        // exclusive top → samples ≤ MAX−1
bound amount in 0..=U256::MAX          // inclusive top in invariant actions
```

**Literal typing (EVM / Foundry harness):**

Bare integer literals default to the **smallest fitting unsigned** type (`u64` … `U256`), never to `address`. To get an `address`, use one of:

| Mechanism | Example |
| --- | --- |
| Typed `let` in `test` / `property` | `let holder: address = 0x…0d01` |
| `as address` cast | `transfer(0x…0d01 as address, amount)` |
| Entity `const` / route param type | `const ZERO: address = 0x…000` |
| Call-site param type | `call transfer(to, amount)` when `to: address` |

Untyped `let amount = 1000000000000000000` in a spec body lowers to `uint256` / `uint128` in the Foundry harness — **not** `address`. Token-scale wei amounts do not need a `> 2^64` workaround.

`let name: Type = expr` is allowed in `test` / `property` bodies; mismatched initializer types are rejected by **T30**.

In a `pure fn` or route body (EVM and Lean), an untyped `let` bound to a literal takes its type from its
first use: `let x = 5; a + x` with `a: u8` makes `x` a `u8`, `let w = 0xa01; w` returned as
`address` makes `w` an address, and `let m = -7` used with an `i16` is an `i16`. A literal
that does not fit that type is **Y01**. An unused literal `let` keeps the default above. A
`let` bound to a typed expression has that expression's type; it is never narrowed.

### Strings and Bytes

```text
"hello world"               // String literal
b"raw bytes"                // Bytes literal → vec![0x72, 0x61, ...]
```

Escapes in string literals (`\n`, `\t`, `\r`, `\\`, `\0`, `\xHH`) decode the same
way as in `b"..."` literals, so `"a\nb".len()` is `3` on every target. A
decoded value that is not valid UTF-8 keeps its raw spelling. The Solidity
backend re-escapes the value and uses a `unicode"..."` literal for non-ASCII
text. An escaped quote (`\"`) is not lexable yet. Import paths, test names
and attribute arguments are taken verbatim.

`s.len()` of a `String` is its length in UTF-8 bytes, not characters:
`"é".len()` is `2` on Solidity and on Lean (`String.utf8ByteSize`).

### Booleans

```text
true
false
```

### Collections

```text
{}                          // Empty HashMap
array(1, 2, 3)              // Array literal → vec![1, 2, 3]
array()                     // Empty array → vec![]
```

#### Storage maps are not values (V78, EVM and Lean)

A `HashMap` member exists only as storage. Outside its member transforms, a route reads
one entry (`m[k]`, `m[k][j]`, `m.exists(k)`), iterates it, or passes it to a `pure fn`
storage parameter. It never copies the map: `let y = m`, `let x = m.insert(k, v)`,
`let inner = m[k]` on a nested map, a map in a send argument, `return`, `emit` or record
value are all **V78** errors on EVM and Lean. A map changes only in its member transform
(`in route(..) => m.insert(k, v)`). A record member with a map field is read through the
field place and is not affected.

A `pure fn` follows the same rule. A map parameter is a storage parameter: the map, or
a row `m[k]` of a nested map, is passed by reference and read in place. A map result
names storage the function was given: a map parameter, a row `m[k]` of one, or an `if`
or call that picks between such maps (a `match` doing so is valid on Lean, X01 on EVM). A map the function builds itself
(`{}.insert(k, v)`, `m.insert(k, v)`), a map bound by `let`, and a map inside another
type (`Option<HashMap<..>>`, a tuple or record holding a map) are **V78** errors. On EVM
a map result carries only its entries: index it (`row(m, k)[j]`) rather than asking
`.exists`, iterating it, or passing it on (X01).

Migration: read through the place instead of a copy, for example

```text
// before
let inner = m_bal[owner];
if inner.exists(k) { inner[k] } else { 0 }
// after
if m_bal[owner].exists(k) { m_bal[owner][k] } else { 0 }
```

and move an update into the member's transform. Before this rule, EVM wrote storage for
`let x = m.insert(k, v)` in a route, while Lean bound a modified copy.

### Optionals

```text
some(42)                    // Some value
none                        // No value
```

On EVM, `Option<T>` is a tagged struct (`Option_uint64`, …), not a
0-sentinel. See [EVM lowering: `Option<T>`](#evm-lowering-optiont).

### Records

```cambrian
Transaction { id: 1, value: 100 }        // Construction
txn { value: new_value }                  // Update (functional)
```

## Expressions

### Arithmetic and Logic

```text
a + b       a - b       a * b       a / b       a % b
a == b      a != b      a < b       a <= b      a > b       a >= b
a && b      a || b      !a
a & b       a | b       a ^ b       a << n      a >> n
```

#### Checked Arithmetic

`+`, `-`, `*` are **checked** — overflow/underflow causes a runtime panic.

```text
a + b       // panics if result overflows the type
a - b       // panics if result underflows
a * b       // panics if result overflows
a / b       // panics (`0x12`) if `b` is zero
a % b       // panics (`0x12`) if `b` is zero
```

Narrowing `as uN` / `as iN` panics (`0x11`) if the value is out of range of the target type; a literal that cannot fit (`300 as u8`, a 41-digit hex `as address`) is refused at compile time (**Y01**). Widening `as` is a no-op (zero- or sign-extend). Wrap-around is `+%` / `-%` / `*%` only. A sign-changing cast (`i64 as u64`, `u64 as i64`) is checked the same way on EVM: a negative value cast to an unsigned type panics. Mixed-sign arithmetic and comparisons use the operator-specific promotion rules below; **V69** rejects pairs for which the relevant rule has no lossless carrier.

`std::math::{divc,divr,divmod,muldiv,muldivmod}` also panic (`0x12`) on a zero divisor, on Lean under both BitVec numerics; `nat` has Lean's total division. Overflow-wrap only covers `+%`/`-%`/`*%`.

`std::math` functions compute at 256 bits; the `muldiv` / `muldivmod` product and the `divc` / `divr` rounding are exact on every target, so of these only a `muldiv` / `muldivmod` quotient can overflow. A `pow`, `abs`, `muldiv` or `muldivmod` result that does not fit the operand type panics (`0x11`) on EVM; on Lean it does under `lean.numerics: overflow-panic`, wraps under `overflow-wrap`, and is exact under `nat`.

#### Wrapping (Unchecked) Arithmetic

`+%`, `-%`, `*%` are **wrapping** — overflow wraps around (modular arithmetic).

```text
a +% b      // wrapping add: u8::MAX +% 1 == 0
a -% b      // wrapping sub: 0u8 -% 1 == 255
a *% b      // wrapping mul: u8::MAX *% 2 == 254
```

On the **EVM target** these lower to per-contract `internal pure`
helpers (`_wadd` / `_wsub` / `_wmul`) wrapped in `unchecked { … }`,
preserving Solidity-0.8 wrap-around semantics without disabling
Cambrian's checked arithmetic elsewhere in the contract. The helpers
are emitted only when the contract uses any wrapping op. The cumulative
price oracle in `examples/uniswap-v2/UniswapV2Pair.cam` is the
canonical use case (`UQ112x112` math intentionally overflows on the
112-bit boundary).

#### Lean numerics (`lean.numerics`)

Source-language `+`/`-`/`*` stay **checked** (above). How the **Lean**
model interprets those operators is selected in `project.yaml`:

| `lean.numerics` | Integer carrier | `+` `-` `*` | `+%` `-%` `*%` |
|-----------------|-----------------|-------------|----------------|
| `overflow-wrap` | `BitVec n` (`u*` and `i*`) | wrapping infix; signed `<`/`/`/`>>` use `slt`/`sdiv`/`sshiftRight` | wrapping infix |
| `overflow-panic` | `BitVec n` | unsigned → `Cambrian.checkedAdd`/`checkedSub`/`checkedMul`; signed → `checkedSAdd`/`checkedSSub`/`checkedSMul` → `RouteResult` fail (`ThrowCode.panic 0x11`) | wrapping infix |
| *(absent)* or `nat` | `Nat` (`u*`/`U256`/`usize`) / `Int` (`i*`) | total/saturating `Nat`/`Int` (default; INTENDED proof model; overflow ignored) | degrades to `Nat`/`Int` `+` |

```yaml
lean:
  numerics: overflow-panic   # or overflow-wrap, or nat (default)
```

`nat` is the default because `overflow-wrap` and `overflow-panic` are both
much harder to prove. It is a **simplified proof model** of real (EVM)
computation: it exists to make Lean proofs easier, not to reproduce
Solidity 0.8 panics, and EVM and Lean may diverge on arithmetic:

- overflow, underflow and division by zero revert on the EVM but succeed in
  Lean. Unsigned `-` is Lean's total saturating `Nat` subtraction
  (`0 - 1 = 0`), overflow on `+`/`*` is ignored, and `/ 0` is Lean's total
  `Nat` division (`x / 0 = 0`, not Panic 0x12);
- `+%` / `-%` / `*%` lower to plain `+` / `-` / `*`;
- `n as u8` lowers to `n`;
- `<<` keeps the overflowed bits.

Signed `/` and `%` are Lean's `Int` operations too. They round differently
from the EVM when the dividend is negative and the division is not exact: the
remainder is never negative, so `-3 / 2` is `-2` and `-3 % 2` is `1`, where the
EVM truncates toward zero (`-1` and `-1`).

Signed values inhabit Lean `Int`. No `% 2^w` or truncation is added, since
it would bring back the proof cost. Every generated entity file repeats this
list in its header. An `expect throw` / `expect panic` whose only failure
source is arithmetic is refused (**L5**) in every mode. Use
`overflow-panic` when the Lean model must match checked arithmetic (signed
overflow uses two's-complement `Int` range checks), or `overflow-wrap` for
bit-accurate wrapping. Single-file mode (one `.cam` without a `project.yaml`)
uses the default `nat`; select another mode with a `project.yaml`. Unknown
values are rejected (`F2`).

#### Automatic Type Widening

When operands have different numeric types, the compiler automatically casts
both to the smallest common type (no explicit casts needed):

**Rule 1 — Same sign:** `max(width)`, keep sign.
```text
m_total: u128 + amount: u64    // amount widened to u128
m_x: i32 + m_y: i64            // m_x widened to i64
```

**Rule 2 — Mixed sign:** signed type with `width = max(2 × unsigned_width, signed_width)`.
```text
m_count: u32 + delta: i8       // both widened to i64
m_val: u64 + offset: i64       // both widened to i128
```

**Rule 3 — u128/U256 arithmetic with signed:** compile error (**V69**; no supported arithmetic carrier covers both ranges).

Mixed-sign arithmetic is computed in the Rule 2 carrier with checked arithmetic: an
overflow of the carrier panics (`0x11`). Converting the result to its destination is a
separate step.

**Mixed comparisons:** `==`, `!=`, `<`, `<=`, `>`, and `>=` convert signed and
unsigned operands to an internal signed 256-bit comparison carrier. The unsigned
operand is zero-extended and the signed operand is sign-extended, preserving
their values. This supports `u128` versus signed integers, but not `U256` versus
signed integers (**V69**): the full unsigned 256-bit range cannot fit in that carrier.
The comparison result is `bool`; this does not introduce a new author-facing
arithmetic type.

**Structural equality:** `==` and `!=` compare `String`, `bytes`, `Vec<T>`,
`Option<T>`, records and enums by value on every target: two records are equal
when every field is equal, two enum values when they are the same variant with
equal payloads, two options when both are `none` or both are `some` of equal
values, two vectors when they have the same length and equal elements. Each
operand is evaluated once. On EVM this lowers to generated `_cam_eq_<T>`
helpers ([`EVM_GAPS.md`](EVM_GAPS.md) § 1.37); on Lean to derived `DecidableEq`.

**Addresses:** `address` and `Address<E>` support `==` and `!=` only. They have no
order, so `<`, `<=`, `>` and `>=` on them are **Y03**; compare their numeric values
instead, as `(a as U256) < (b as U256)`. `""` is a string, not an address: using it
where an address is expected is **Y01**, and comparing an address with it is **Y03**
(**V20** on every target when the address is a member, `msg::sender` or `sys::address`
and the comparison is in a route `where` clause, an `if` condition or a member transform).
Write the zero address as `0 as address`.

**U256:** any unsigned type auto-widens to U256 when combined with a U256 operand.
Integer literals adapt automatically: `m_balance + 1` where `m_balance: U256` casts `1` to `U256`.

Full widening table:

| | u8 | u16 | u32 | u64 | u128 | U256 | i8 | i16 | i32 | i64 | i128 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| **u8** | u8 | u16 | u32 | u64 | u128 | U256 | i16 | i16 | i32 | i64 | i128 |
| **u16** | u16 | u16 | u32 | u64 | u128 | U256 | i32 | i32 | i32 | i64 | i128 |
| **u32** | — | — | u32 | u64 | u128 | U256 | i64 | i64 | i64 | i64 | i128 |
| **u64** | — | — | — | u64 | u128 | U256 | i128 | i128 | i128 | i128 | i128 |
| **u128** | — | — | — | — | u128 | U256 | ERR | ERR | ERR | ERR | ERR |
| **U256** | — | — | — | — | — | U256 | ERR | ERR | ERR | ERR | ERR |
| **i8–i128** | (symmetric) | | | | | | i8 | i16 | i32 | i64 | i128 |

### Evaluation order

This rule is normative for every backend. When two operands can fail, it decides which
failure the caller sees.

- **Strict operands are evaluated left to right, each exactly once.** This covers binary
  operands, call arguments (`pure fn`, `std::` helpers, `hashOf`, `evm::encodeCall`),
  record fields, tuple slots, enum payload arguments and iterator adapter arguments.
  For `f(a) + g(b)`, if both calls fail, the failure of `f(a)` is the one reported.
- **A send** `msg(args) ~> dest with { value: v, ... }` evaluates `dest` first, then
  `args` left to right, then the options. Each is evaluated once: the zero-destination
  check and the call use the same address.
- **A deploy** `deploy E(args) with { value: v }` evaluates `args` left to right, then
  the options.
- **`take(n)`** evaluates `n` once, before traversal and before the terminal
  initializer (`fold(init, …)`), even when the input is empty. A `take` whose limit is
  reached stops the iteration before earlier stages run on another element. Each
  `take` stage counts on its own.
- **`&&`, `||`, `if` and `match` arms are lazy.** The right operand of `&&` (`||`) runs
  only when the left one is `true` (`false`), and only the selected branch runs.
- Storage maps passed to a function are read in place, not copied first.
- **A discarded value still evaluates.** `let _ = e`, `let _x = e` with `_x` unread,
  and the other slots of `(a, b).0` run for their failures: `let _ = 1 / d` reverts
  when `d` is zero. A slot that names a storage map (`let _ = (m, 1 / d)`) reads
  nothing; the keys on its way (`m[k]`) still evaluate.

### Field Access and Indexing

```text
record.field                // Field access
map[key]                    // Index access (missing key → type default, e.g. 0)
expr as Type                // Type cast (narrowing `as uN` panics 0x11 if out of range)
```

A missing `HashMap` key does **not** revert. `m[k]` (and nested `m[k1][k2]`)
returns the value type's default — `0` for numeric maps — the same as a
Solidity `mapping`. Stored `0` and an absent key are indistinguishable through
`[]`. Use `m.exists(k)` / `m.contains(k)` when membership matters. This is
intended.

### Method Calls

```text
list.len()
map.exists(key)
map.contains(key)            // alias of exists(); preferred name on EVM
map.is_empty()               // true iff len() == 0
items.iter().filter(|x| x > 0).collect()
```

`HashMap` exposes a small membership / cardinality surface that lowers
to native primitives on every backend:

| Method            | EVM (Solidity)                                                          | Lean                                                          |
|-------------------|-------------------------------------------------------------------------|------------------------------------------------------------------------|
| `m.exists(k)`     | `m_exists[k]` (companion bool mapping kept in sync by the writers).     | `Cambrian.AddressMap.contains` / `lookup` + `Option.isSome`.           |
| `m.contains(k)`   | `m_exists[k]` (same lowering as `exists`).                              | same as `exists`.                                                      |
| `m.is_empty()`    | `m_keys.length == 0` (iterable companion array, see `for (k, v) in m`). | `AddressMap.isEmpty` (or ghost `{m}_keys` when iterated).              |
| `m.len()`         | `m_keys.length`.                                                        | `AddressMap.length` (pair count; ghost `{m}_keys.length` when iterated). |

**EVM `Vec` length accessor.** A `Vec<T>` entity member is an internal dynamic
array on EVM (Solidity's public-array getter only takes an index), so every
`Vec` member `m_items` also gets
`function m_itemsLength() public view returns (uint256)` in the deployed
contract. Generated Foundry tests and invariant handlers read
`m_items.len()` through it; off-chain clients may use it too. The accessor is
part of the public ABI of every entity with a `Vec` member.

`m.cam_get(k)` is another spelling of `m[k]`. `len()` (also spelled `length()`, or
the field `xs.length`) and `is_empty()` also apply to a `Vec`,
a `String` and `bytes`; `b[i]` indexes `bytes` as a `u8` and fails out of
range like a `Vec` index. A map parameter of a `pure fn` has `len()`,
`is_empty()` and `keys()`: on EVM the call passes the member's key array with
it. In a member transform a `let` name of a map (`let q = m; q.len()`) reads as the
map itself. On EVM only a whole member map has a key array: `len()`, `is_empty()`,
`keys()`, `values()` and iteration of an inner map `m[k]` are refused (**X01**; **I17**
in an invariant `check`).

### Control Flow

```text
if condition { then_expr } else { else_expr }

match m_status {
    Status::Active => 1,
    Status::Paused => 0,
    _ => 2
}

let x = compute();
x + 1
```

### Iteration (`for`)

`for x in iter { body }` is a value-producing expression — semantically
equivalent to `iter.map(|x| body).collect::<Vec<_>>()`. The iterator
can be a half-open range (`start..end`) or any expression that resolves
to a `Vec<T>`.

A range yields `start`, `start + 1`, …, `end - 1`. When `start >= end` it is
empty: a `for` over it runs zero times and a `.fold` returns its initial value.
This holds for signed and unsigned items and for ranges in route actions as well
as in expressions. Each endpoint is evaluated once, `start` before `end`.

```cambrian
pure fn double_all(xs: Vec<u32>) -> Vec<u32> {
    for x in xs { x * 2 }
}

pure fn first_n(n: u32) -> Vec<u32> {
    for i in 0..n { i }
}
```

**Cross-target support:**

| Form                                                  | EVM | Lean |
| ----------------------------------------------------- | :-: | :---------: |
| `for x in start..end { body }`                        |  ✓  |      ✓      |
| `for x in vec_expr { body }`                          |  ✓  |      ✓      |
| `(start..end).fold(init, \|acc, x\| body)`            |  ✓  |      ✓      |
| `vec_expr.fold(init, \|acc, x\| body)`                |  ✓  |      ✓      |
| `xs.iter() / .map() / .filter() / .take()` chains     |  ✓  |      ✓      |
| `xs.enumerate()` and `for (i, x) in xs.enumerate()`   |  ✓  |      ✓      |
| `for (k, v) in m.iter()` / `for (k, v) in m`          |  ✓  |      ✓      |
| `m.values().collect()` / `m.keys().collect()`         |  ✓  |      ✓      |
| `.fold` with record/tuple accumulator                 |  ✓  |      ✓      |
| `\|x\| body` (closure as a value, outside `.fold`)    |  ✗  |      ✗      |

The accumulator's type is the type of `init`. An untyped integer literal `init` takes
the type the fold's result is checked against (an argument, a result, a typed `let`);
with nothing to check against, as in `let s = xs.fold(0, |acc, x| acc + x)` or
`xs.fold(0, f) + y`, the accumulator is `U256` (`i256` for a negative literal). It never takes the
literal's default (`u64`): the closure is typed after the accumulator, so a narrower
default would make `acc + x` over a `U256` element a type error. Write `0 as u32` for a
narrower accumulator.

On EVM, all supported `for` and chain shapes fuse into a single
Solidity `for`-loop. `.fold` lowers to a sibling for-loop that
threads its accumulator across iterations — scalar, tuple, and
record accumulators are all supported (the only rejected shape is
an in-memory `HashMap` accumulator, since Solidity has no in-memory
mappings; use a storage map instead). Patterns like the canonical
Babylonian sqrt below lower directly:

```cambrian
pure fn babylonian_sqrt(x: U256) -> U256 {
    (0..7).fold(
        x,
        |r, _i| if r == 0 { 0 } else { (r + x / r) / 2 }
    )
}
```

See `contracts/fold_evm.cam` and `contracts/loop_evm.cam` for fixtures; iterator
chain fusion is covered by `evm12_*` tests in `test_codegen_evm.rs`.

#### Action-level `for` (effectful loops)

Inside a route body, `for <pat> in <iter> => [ <actions> ]` runs the
action list once per element. Unlike the expression-level `for`,
this form does **not** produce a value — it sequences effects (sends,
deploys, plain transfers, state writes, lets) per iteration.

```cambrian
entity Airdrop {
    routes {
        airdrop(amount: uint256, recipients: Vec<address>) => [
            for r in recipients => [
                ~> r with { value: amount }
            ]
        ]
    }
}
```

EVM lowers this to a Solidity `for` loop and Lean to a fold over the
iterated list. Iterator sources may be:

- a route parameter `Vec<T>`,
- a state member `Vec<T>` or `HashMap<K, V>` (with `for (k, v) in m`
  sugar that walks the map's parallel keys array),
- a half-open range `start..end`.

**Loop body restrictions (V29).** To preserve the
checks-effects-interactions invariant on EVM, the loop body cannot contain:

- a `var x = msg(args) ~> dest` capture (synchronous return capture
  cannot be carried across iterations safely),
- `return(...)` (a route returns at most once).

If you need any of these, do the loop-free part outside the loop and
keep the loop body as effects-only.

### Blocks

Blocks can appear in `let` bindings, as final expressions, or nested within other blocks:

```cambrian
{
    let a = f(x);
    let b = g(a);
    a + b
}
```

Nested blocks:

```cambrian
let result = {
    let intermediate = {
        let step = x * 2;
        step + 1
    };
    intermediate + 10
};
```

## Entity Declaration

An entity is the core unit — a stateful contract with routes (message handlers)
and members (state variables).

```cambrian
entity Token {
    // Inner type aliases
    type Amount = U256

    // Records (entity-scoped)
    record Allowance {
        spender: address,
        amount: Amount
    }

    // Enums
    enum Status { Active, Paused }

    // Constants
    const MAX_SUPPLY: Amount = 1_000_000
    const DECIMALS: u8 = 18

    // Macros (state-aware helper functions)
    macro remaining() -> Amount = {
        MAX_SUPPLY - m_supply
    }

    // Routes (message handlers)
    routes {
        #[factory_only]
        constructor() => []
        mint(to: address, amount: Amount)
        where amount <= @remaining() : throw 1
        => []
    }

    // Members (state variables with transformations)
    m_supply: Amount {
        in constructor() => 0
        in mint(_, amount) => m_supply + amount
    }
}
```

## Routes

Routes are message handlers inside a `routes { }` block. Each route can have
`from` (sender verification), `where` (preconditions), a return type, and a body.

### Regular Route

```cambrian
transfer(to: address, amount: U256)
from Owner(m_owner_key)
where amount > 0 : throw 100
&& m_balance >= amount : throw 101
=> [
    Receipt(to, amount) ~> msg::sender
]
```

### View Route

Cannot modify state (no member transforms allowed). Used for read-only queries.

```cambrian
view getBalance() -> U256 => [
    return(m_balance)
]
```

A value-bearing `return(expr)` requires a declared `-> T` on the route
(**V42**). A bare `return` / `return()` (no value) is a valid early exit
and does not need a return type. Without `-> T`, the EVM backend would
emit `return expr;` inside a function with no `returns(...)` clause
(solc 8863).

### Pure Route

Cannot access state, msg:: context, macros, or temporal refs. Result depends only
on arguments — fully deterministic.

```cambrian
pure add(a: u64, b: u64) -> u64 => [
    return(a + b)
]
```

### Init Route

Special one-time initialization route. Each entity can have at most one `init` route.
It creates a default state and initializes it. Cannot have `from` clauses or a return type.

```cambrian
init setup(owner: address, supply: U256)
where supply > 0 : throw 1
=> [
    // member transforms set initial values
]
```

### Private Route

A `private` route is not part of the contract's external interface. Other
routes of the same entity invoke it with the `call` action:

```cambrian
entity Vault {
    routes {
        deposit(amount: U256) => [
            call credit(amount)
        ]
        private credit(amount: U256) => []
    }
    m_balance: U256 { in credit(amount) => m_balance + amount }
}
```

`call` is an in-process invocation: the callee runs against the same
instance and the same message context, so `msg::sender` inside the callee
is the original caller. On EVM a private route lowers to an `internal`
Solidity function `_name` (not part of the ABI) and `call` lowers to a
direct internal call; on Lean the callee receives the caller's `ctx`. A
same-entity *send* to a private route (`r() ~> Self.address()`) is an
external self-call instead: it goes through a generated `payable` wrapper
`_camSelf_r`, which only runs when `msg.sender == address(this)` and a
transient-storage flag set by the generated caller `_camSelfCall_r` is
present. The wrapper clears the flag before the body runs, so calldata that
a route forwards to `this` cannot reach a private route. A send to *another*
instance of the same entity (`r() ~> E.address(k)`) is an ordinary external
call when `r` is public; when `r` is private the destination must be this
instance, checked at run time (`require(dest == address(this),
"cam:self-only")`) before the self-call. A
`view` route may only `call` routes that have no member transforms and no
state-changing actions, transitively (**V9**).

### Extern Entity Declarations

`extern entity` declarations describe the surface of a *foreign*
contract — one that lives outside the current Cambrian project but
that this contract needs to call. They are interface stubs: there is
no body, no member section, no transforms, only route signatures.

```cambrian
extern entity Token {
    route transfer(amount: U256);
    view route balanceOf(who: address) -> U256;
    accept route deposit() -> bool;
}

entity Caller {
    routes {
        #[factory_only]
        constructor(t: Address<Token>) => []
        ping(amount: U256) => [
            transfer(amount) ~> m_token        // typed send
        ]
        view checkBalance(who: address) -> U256 => [
            var b = balanceOf(who) ~> m_token; // var-call captures return
            return(b)
        ]
    }
    m_token: Address<Token> {
        in constructor(t) => t
    }
}
```

| Modifier        | Solidity mapping              | Notes                                                                      |
|-----------------|-------------------------------|----------------------------------------------------------------------------|
| (none)          | non-payable, non-view         | Default mutating route.                                                    |
| `view route`    | `view`                        | Read-only; valid in EVM `staticcall` paths.                                |
| `accept route`  | `payable`                     | Allows attached `value:` on the call site (mirrors entity-route semantics).|

Use it whenever:

- The target contract is built separately (audited library, third-party
  ERC-20, an ABI you reference but don't own).
- You want typed `Address<Token>` members and var-calls (`var x =
  msg(args) ~> dest`) without including the implementation in the
  build graph.

**Codegen behaviour:**

- **EVM:** the transpiler emits a populated Solidity
  `interface I<Name> { ... }` declaration with the listed routes (and
  the right `view` / `payable` modifiers). The interface is referenced
  by every `~> dest` and `var ... ~> dest` whose target type is
  `Address<Name>`.
- **Lean:** each extern route becomes a function of the program's host
  (`host.<Name>_<route>`), which may behave as the project's
  `lean.external_calls` summary allows. See
  [Lean target — deploy, transfer, and fail surfaces](#lean-target--deploy-transfer-and-fail-surfaces).

**Validator contract:**

- **V30** — duplicate `extern entity` name within the program, or
  collision with a real `entity` of the same name.
- **V31** — duplicate route signature inside the same `extern entity`
  block.
- **V23** — typed sends still resolve their target route; an extern
  route lookup that misses fires V23.
- **V32** — `deploy ExternEntity(...)` arity is intentionally **not**
  enforced (the constructor surface is unknown).
- **E22** *(EVM target)* — a typed send whose destination resolves to
  an entity name that's neither in `program.entities` nor declared as
  `extern entity` is rejected at validation time.

Since `extern entity` is a pure surface declaration, the routes inside
it inherit the same `from` / `where` / `accept` parsing rules as
regular routes but never carry a body.

### Route Body Actions

```cambrian
settle(amount: U256) => [
    // Send a message to a destination
    Transfer(amount) ~> m_target

    // Send with options (attached value)
    PaymentReleased(amount) ~> m_seller with { value: amount }

    // Plain value transfer (no function call, just send ETH)
    ~> m_recipient with { value: amount }

    // Conditional actions
    if amount > 1000 => [
        Notify(amount) ~> admin
    ] else [
        Ack() ~> msg::sender
    ]

    // Let bindings
    let fee = compute_fee(amount);
    TransferWithFee(amount, fee) ~> target

    // Call a private route
    call credit(amount)

    // Return value (for view/pure routes)
    return(m_balance)
]
```

#### `return` / `throw` control flow (EVM + Lean)

`return(...)` and `throw` / `throw Name(...)` are **terminators**: later
actions in the same route (or phase) body do not run. On EVM this matches
Solidity `return` / `revert`. On Lean, world-threaded and fail-mode route
bodies short-circuit the same way (no dead `emit` / send after a
terminator). This is intentional alignment: **EVM is ground truth** for
the Lean model.

#### Send Options (`with`)

The `with { ... }` block after `~>` provides message parameters. On EVM
and Lean the supported option is `value`; a raw transfer also takes `data`.

```cambrian
// Without options (uses platform defaults)
Transfer(amount) ~> dest

// With explicit options
Transfer(amount) ~> dest with { value: amount }

// Plain value transfer (no message body, no function call)
~> dest with { value: amount }

// Options:
// - value: native ETH attached to the call / transfer
// - data (alias payload): calldata of a raw transfer `~> dest with { ... }`
```

On **EVM** and **Lean** every other option is an error (**E16**), never dropped: the
options of other platforms (`bounce`, `flags`, `currencies`, `stateInit`, …), `data` /
`payload` on a typed send or `deploy`, a duplicated option, and options not written as a
`{ ... }` literal.

On **EVM**, `with { value: n }` attaches `n` wei to the CALL / CREATE and
debits the sender balance. On **Lean**, the same option:

- for a **typed send** / `var` capture, threads `n` into the callee
  `MsgCtx` via `Cambrian.MsgCtx.withValue` (so `msg::value` in the callee
  matches Forge); a send without `value` gives the callee `msg::value = 0`, as
  on EVM (an internal `call route()` keeps the caller's message);
- for a **dynamic** send (`~> expr` where `expr` is not a static
  `Entity.address(...)`), emits `Cambrian.WorldState.transfer` before the
  dispatch axiom so balances move like on-chain ETH.

On **EVM**, every send — typed, raw value (`~> dest with { value }`) and raw
payload — first checks `require(dest != address(0), "Cambrian EVM: zero send
destination")`, so a send to the zero address reverts the route instead of
burning the value. Lean does not model this revert yet (see
[`EVM_GAPS.md` § 6.1](EVM_GAPS.md#61-zero-address-send-destination)).

### Remapping a typed call's failure (`on revert`)

A typed message send may name the error the route aborts with when the call
itself fails:

```text
sendIt: [ var ok = transfer(to, 1) ~> t on revert throw 112; ]
checkIt where ok : throw 112: []

pay(t: Address<Token>, to: address) => [ transfer(to, 1) ~> t on revert throw Refused(to) ]
```

- **What counts as a failed call:** the callee reverts (any reason, including a panic or running
  out of gas), the funding of `with { value }` fails, the target has no code, or the reply does not
  decode as the declared return type. The route then aborts with the named `throw` instead of the
  callee's error.
- **Not remapped:** everything the caller does itself. The receiver and arguments are evaluated
  before the call, once, in their usual order. The zero-destination guard and the route's own
  `where` guards keep their codes. A successful `false` reply is not a failure: the route's own check
  (`where ok : throw 112`) handles it.
- **Nothing is contained:** the route still aborts, so every state change, the callee's and the
  caller's, rolls back as for any revert. `Name(args)` arguments are evaluated only on the failure
  path, against the caller's state as of the call; a `var` capture of the call is not in scope for
  them.
- **Scope (E34):** only a typed send `msg(args) ~> dest` or `var x = msg(args) ~> dest;` whose
  receiver type is declared (`Address<E>`, an extern route), not a private route (an internal call
  has no revert), with a reply that is a static scalar (`bool`, an integer, an address, `bytesN`).
  Not on raw `~> dest` or `deploy`.
- **EVM lowering:** a low-level `call` with `abi.encodeCall`, followed by
  `if (!ok || dest.code.length == 0 || reply.length < 32 || !<reply word fits>) <throw>`, then the
  decoded reply.
- **Lean lowering:** the call's lines, whatever the receiver (a resolved route, the host's
  `_inProgram` field or the summarised host), run in a nested `do` block whose error is replaced by
  the named one (`.mapError (fun _ => …)`).

`on` and `revert` are not reserved words: `on revert` is one token, so both stay usable as names.

### From Clause (Sender Verification)

Checks that `msg::sender` matches a computed entity address.
Multiple sources can be joined with `|` (OR).

```cambrian
// Single sender
withdraw() from Owner(m_owner_id) => []

// Multiple allowed senders
pause() from Owner(m_owner_id) | Admin(m_admin_id) => []

// Multiple branches must agree on the failure surface (V60)
resume() from Owner(m_owner_id) : throw Unauthorized()
    | Admin(m_admin_id) : throw Unauthorized()
    => []
```

When a route lists more than one `from` branch, every branch must use the
same `: throw` annotation (**V60**): mixed numeric codes or mixing named vs
numeric throws are rejected.

There is no contained-failure (`try` / `catch`) mechanism: a failing
`where`, `from` or `throw` aborts the whole route. To give a failed call the
caller's own error, see [`on revert`](#remapping-a-typed-calls-failure-on-revert).

### Where Clause (Preconditions)

Guards with error codes. Multiple conditions are chained with `&&`.

```cambrian
take(amount: U256)
where amount > 0 : throw 100
&& m_balance >= amount : throw 101
=> []
```

The `: throw N` form lowers to a numeric `revert("throw(N)")` on EVM. To use a typed Solidity
custom error instead, declare an `error` (see [Custom Errors](#custom-errors-evm))
and write `: throw ErrorName(args)`.

## Events (EVM)

`event` declarations describe Solidity log topics. They can appear at
program scope (file scope) or inside an entity's `routes { }` block,
and are emitted with the `emit` action.

```cambrian
entity ERC20 {
    event Transfer(indexed src: address, indexed dst: address, amount: U256);
    event Approval(indexed owner: address, indexed spender: address, amount: U256);

    routes {
        transfer(dst: address, amount: U256) => [
            emit Transfer(msg::sender, dst, amount);
        ]
    }
    // ...
}
```

**Rules:**

- A parameter may be marked `indexed` — at most three indexed
  parameters per non-anonymous event (EVM ABI topic limit, enforced by
  **V36** on EVM-domain targets only; other domains ignore `indexed`).
- `emit Name(args)` arity / argument types must match the declaration
  (**V35**); integers widen to the declared widths, and a narrowing needs `as`
  (**Y01**).
- `emit` of an undeclared event is rejected by **V34**.
- Pure routes cannot `emit` (V11).

**Target lowering:**

- **EVM:** declarations lower to Solidity `event Name(...);`; `emit`
  lowers to `emit Name(args);`. Program-scope events are emitted at
  file scope.
### Member-centric entities and events (EVM)

Member transforms (`m_x: T { in route(...) => ... }`) update storage but
**do not** emit logs. Observability (ERC-20 indexers) requires explicit
`emit` actions in the **route body** for every mutating route.

Canonical pattern:

1. Declare `event` on the entity (`Transfer`, `Approval`, custom events).
2. In each mutating route, `emit` in the route action list (both state and log
   must reflect success).
3. Constructor mint: `emit Transfer(ZERO, holder, supply)` alongside
   `m_balances` init in the member transform.
4. Zero-value / self-transfer: still `emit Transfer(sender, to, 0)` when the
   route succeeds — do not early-return in the route body to skip the log.
5. Burn: `emit Transfer(holder, ZERO, amount)` in the route; the member transform
   updates `m_total_supply` / balances separately.

**W10** (warning) fires when a mutating route updates a
member whose name contains `balance` or `allowance` (type `U256` or
`HashMap<_, U256>`) via a member transform but the route body has no `emit`.

## Custom Errors (EVM)

`error` declarations describe Solidity custom-error ABIs. They can
appear at program or entity scope and are raised either through a
`throw Name(args)` action or from a `where` / `from` clause via
`: throw Name(args)`.

```cambrian
error InsufficientBalance(have: U256, need: U256);

entity Owner {
    identity m_id: u64

    routes {
        #[factory_only]
        constructor() => []
    }
}

entity Vault {
    identity m_owner: u64

    error Unauthorized();

    routes {
        #[factory_only]
        constructor() => []

        withdraw(amount: U256)
        from Owner(m_owner)
        where m_balance >= amount : throw InsufficientBalance(m_balance, amount)
        => [
            ~> msg::sender with { value: amount }
        ]

        kill()
        from Owner(m_owner) : throw Unauthorized()
        => [
            throw Unauthorized()
        ]
    }

    m_balance: U256 {
        in constructor() => 0
        in withdraw(amount) => m_balance - amount
    }
}
```

**Rules:**

- `throw Name(args)` references must match an `error` declaration
  visible at program or entity scope (**V38**).
- Argument arity / types must match the declaration (**V39**); integers
  widen to the declared widths, and a narrowing needs `as` (**Y01**).
- The legacy numeric form `throw N` and `: throw N` is unchanged and
  continues to work (lowers to `revert("throw(N)")`).

**Target lowering:**

- **EVM:** declarations lower to Solidity `error Name(...);`;
  `throw Name(args)` lowers to `revert Name(args);`. Program-scope
  errors are emitted at file scope.

## EVM `receive` / `fallback` Routes

The route names `receive` and `fallback` are reserved on the EVM
target and lower to Solidity's special functions of the same name.

```cambrian
entity EthVault {
    routes {
        accept receive() => [
            // any Cambrian effects / member transforms
        ]

        fallback() => [
            // optional, runs on calls with no matching selector
        ]
    }
    // ...
}
```

**Rules:**

- Both routes must take no parameters and have no return type
  (`view` / `pure` are also rejected) — enforced by **V40**.
- `receive` must carry the `accept` modifier (V40); the generated
  `receive() external payable` is always `payable`.
- `fallback()` is `payable` when it is declared `accept` or reads
  `msg::value`; otherwise it rejects value. Lean applies the same rule: a
  non-zero value transfer to a non-payable `fallback()` throws
  `platform::NonPayableValue`, and a zero one runs it.
- An entity may declare at most one of each (**V41**).
- `transfer` / `send` forward only 2300 gas. A `receive` that writes
  state cannot run under that stipend (EVM forbids `SSTORE` below 2300
  gas), and neither can a `from Entity(args)` guard naming another entity
  or other identity values: it resolves the CREATE2 address through a
  `STATICCALL` to the factory. `from Self(<own identity members>)` lowers
  to `msg.sender == address(this)` and is free. Send value with
  `~> dest with { value }` (a full-gas `call`) when the receiver does more
  than emit an event.

## Members (State Variables)

Members define state and how it transforms when routes are triggered.

```cambrian
m_balance: U256 {
    in constructor(initial) => initial
    in deposit(amount) => m_balance + amount
    in withdraw(amount) => m_balance - amount
}

// Member with no transforms (set externally or remains default)
m_metadata: String {}
```

### Identity Members

Identity members define the fields that determine the contract's
deterministic (CREATE2) address. They are immutable — no transforms or
default values are allowed. Constructor parameters are ordinary deploy
arguments and do not affect the address.

```cambrian
entity Vault {
    identity m_id: u64          // affects address, set at deploy

    routes {
        #[factory_only]
        constructor(initial_balance: u64) => []  // regular arg, not static
    }

    m_balance: u64 {
        in constructor(initial_balance) => initial_balance
    }
}
```

An entity without identity members is a singleton: it deploys at a fixed
address and `Entity.address()` takes no arguments.

### Temporal References

Inside a member transform, `^member_name` refers to the **already-computed**
value of another member in the same route execution. The transpiler ensures
correct computation order via topological sorting.

Route actions read both versions too. A plain `m_count` in an action is the
value the phase began with, and `^m_count` is the value the phase commits
(see [Execution Model](#execution-model)). Naming a value with `let` does not
change which version it is.

`^member` in a route-level `where`, a `from` clause or a member default is a
**V43** error: none of them runs after a commit.

Of a `HashMap` member only an entry can be read this way: `^m_map[k]`.
`^m_map.len()`, `.is_empty()`, `.keys()`, `.exists(k)` and iteration over
`^m_map` are **X01** on EVM and Lean.

On EVM a transform of a map that reads `^m_map[k]`, or `^` of a `Vec` the phase
pushes to, runs after the phase's other writes. It may not also read the old value
of a member written before it (**X01**): compute the new value from old ones instead
of `^`, or split the transform over two phases.

```cambrian
m_count: u64 {
    in addItem() => m_count + 1
}

m_is_full: bool {
    in addItem() => ^m_count >= MAX_ITEMS
    //              ^^^^^^^^ uses the NEW value of m_count
}
```

### Transform Parameters

Transform parameter patterns mirror route parameters but can use `_` for ignored args.

```cambrian
m_balance: U256 {
    in transfer(to, amount) => m_balance - amount
    in transferFrom(sender_addr, _, amount) => m_balance + amount
}
```

A member has at most one transform per route (per phase in a phased route). Several
transforms for one route do not compose; write them as one expression (`let` steps in a
block) instead. A second one is **V80**.

### Appending to `Vec<T>` Members

A transform whose final expression is `<member>.push(arg)` against a
`Vec<T>`-typed member lowers as a statement-level append rather than a
recomputation of the whole vector. The body may freely introduce
`let` bindings before the `.push(...)`:

```cambrian
m_all_pairs: Vec<address> {
    in createPair(tokenA, tokenB) => {
        let pair = UniswapV2Pair.address(min_addr(tokenA, tokenB),
                                         max_addr(tokenA, tokenB));
        m_all_pairs.push(pair)
    }
}
```

On EVM this lowers to a literal `m_all_pairs.push(pair);` against the
`address[]` storage array; on Lean it appends to the member's list.
`.push(...)` is **only** legal as
the tail of a `Vec<T>` member transform — it is rejected anywhere else
(including inside pure functions or `let` initialisers).

### Per-Transform `let` Scoping

Each transform body that introduces a `let` (or otherwise needs its
own scope) is emitted inside its own `{ … }` block on EVM. Sibling
transforms for the same route can therefore reuse the same `let` name
without colliding:

```cambrian
m_get_pair: HashMap<U256, address> {
    in createPair(tokenA, tokenB) => {
        let pair = UniswapV2Pair.address(min_addr(tokenA, tokenB),
                                         max_addr(tokenA, tokenB));
        m_get_pair
            .update(hashOf(tokenA, tokenB), pair)
            .update(hashOf(tokenB, tokenA), pair)
    }
}

m_all_pairs: Vec<address> {
    in createPair(tokenA, tokenB) => {
        let pair = UniswapV2Pair.address(min_addr(tokenA, tokenB),
                                         max_addr(tokenA, tokenB));
        m_all_pairs.push(pair)
    }
}
```

## Pure Functions

Declared at top level, outside entities. Cannot access state, msg::, macros, or temporal refs.

```cambrian
pure fn check_bit(mask: u32, index: u8) -> bool {
    (mask >> index) & 1 == 1
}

pure fn clamp(value: u64, min_val: u64, max_val: u64) -> u64 {
    if value < min_val { min_val } else { if value > max_val { max_val } else { value } }
}
```

## Libraries and `using`

Cambrian offers two complementary mechanisms for organising and reusing
`pure fn` helpers.

### `using ... for T` — method-call sugar

```cambrian
pure fn double(x: U256) -> U256 { x * 2 }
pure fn triple(x: U256) -> U256 { x * 3 }

using { double, triple } for U256;

entity Foo {
    routes {
        bump() => []
    }
    m_n: U256 { in bump() => m_n.double().triple() }
}
```

`recv.fn(args)` rewrites to `fn(recv, args)` at AST-resolution time
(pre-codegen pass, [src/using_rewrite.rs](../cambrian-transpiler/src/using_rewrite.rs)).
The rewrite is pure sugar — no runtime cost, and the EVM and Lean
backends see the same desugared call. Chained calls (`x.double().triple()`)
work because the rewriter inspects each `pure fn`'s declared return type.

**Validators:**

- **V55** — `using` method-name collides with a built-in for the
  receiver type (`Vec` / `HashMap` / `String` / `Address`).
- **V56** — `using { fn1 } for T;` or `using LibName for T;` references
  an undeclared `pure fn` / `library`.
- **V57** — referenced `pure fn`'s first parameter type does not match
  the `for` type.

### `library Name { ... }` keyword

A named scope of `pure fn` + `const` + `type` items, used either through
direct qualified calls or via `using LibName for T;` sugar:

```cambrian
library SafeMath {
    const LIMIT: U256 = 1_000_000
    pure fn add(a: U256, b: U256) -> U256 { a + b }
    pure fn sub(a: U256, b: U256) -> U256 { a - b }
}

using SafeMath for U256;

entity Vault {
    routes {
        deposit(amount: U256) => []
    }
    m_balance: U256 { in deposit(amount) => m_balance.add(amount) }
    m_cap: U256 { in deposit(amount) => SafeMath.LIMIT }
}
```

Library functions are called as `x.add(y)` (through `using`),
`SafeMath.add(x, y)` or `SafeMath::add(x, y)`; constants as
`SafeMath.LIMIT` or `SafeMath::LIMIT`. Inside a library body, sibling
functions and constants are referenced unqualified. `+` / `-` / `*` are
already checked, so overflow panics without an explicit precondition.
A library `pure fn` cannot carry a `where` clause.

```cambrian
library Wad {
    const ONE: U256 = 1_000_000_000_000_000_000
    pure fn mul(a: U256, b: U256) -> U256 { a * b / ONE }
    pure fn sq(a: U256) -> U256 { mul(a, a) }
}
```

**Body items:** only `pure fn`, `const`, and `type` aliases. Library
bodies may not access state, `msg::*`, or temporal references — this is
the same purity envelope as a free `pure fn`.

**EVM lowering:** one Solidity `library Name { ... }` block per Cambrian
`library`, with each `pure fn` lowered to an `internal pure` (or
`internal view`, when the body reads no state) Solidity function.
Call sites use the `LibName.fn(args)` qualifier:

```solidity
library SafeMath {
    function add(uint256 a, uint256 b) internal pure returns (uint256) { ... }
    function sub(uint256 a, uint256 b) internal pure returns (uint256) { ... }
}

contract Vault {
    function deposit(uint256 amount) external {
        m_balance = SafeMath.add(m_balance, amount);
    }
}
```

Free `pure fn`s (declared outside any `library`) continue to lower to
top-level Solidity free functions, so existing fixtures are unchanged.

**Lean lowering:** libraries are flattened into free pure fns before
emission: each library `pure fn` / `const` becomes
`def LibName_name …` in `Cambrian/Generated/Pure.lean` (a constant is a
zero-argument definition), and every call form above lowers to
`(Cambrian.Generated.Pure.LibName_name …)`. A library function that can fail
returns a `RouteResult`, and the failure propagates through
library-to-library calls as in any other pure fn. `HashMap.values().fold` /
`.keys().fold` on a map parameter in a `pure fn` body is supported.

**Iteration order.** `keys()`, `values()` and `iter()` visit a map in the order of
the EVM's key list, on Lean too: a new key goes last, a write to a key already
there keeps its place, and `remove` moves the last key into the gap. On Lean
(default profile) `Cambrian.AddressMap` stores its entries in that order; a proof
about reads after `insert` / `remove` uses the lemmas `lookup_insert_self`,
`lookup_insert_ne`, `lookup_remove_self`, `lookup_remove_ne` and `keys_insert`
rather than unfolding them.

**Validators:**

- **V47** — duplicate item name inside a `library`.
- Items other than `pure fn` / `const` / `type` are a parse error.

See `cambrian-transpiler/tests/test_library.rs` and
`cambrian-transpiler/tests/test_using.rs` for the full coverage matrix
(parser, rewrite, codegen, solc round-trip).

## Macros

Entity-scoped helper functions that CAN access state. Referenced with `@name(args)`.

```cambrian
macro is_owner() -> bool = {
    msg::sender == m_owner
}

// Usage in where clause:
routes {
    admin_action()
    where @is_owner() : throw 403
    => []
}
```

A macro call means its body with the arguments bound to the parameters; member
reads in it follow the same phase-entry rule as reads at the call site. On EVM a
call evaluated before the phase writes storage compiles to a call to an
`internal view` function `_cam_macro_<name>` (one per distinct signature), which
keeps large routes within Solidity's stack and contract-size limits. A call after
the phase's commit, inside a snapshotted loop, or whose body reads `^m` or passes
a map or a tuple is expanded in place instead.

## Records

Named product types with fields. Can be declared at top level or inside entities.

```cambrian
record Transaction {
    id: u64,
    sender: address,
    value: U256,
    confirmed: bool
}
```

**Construction:** `Transaction { id: 1, sender: addr, value: 100, confirmed: false }`

**Functional update:** `txn { confirmed: true }` (creates new record with one field changed)

Construction and update are ordinary expression values. They can appear in a
route `let`, `return(...)`, call arguments, `some(...)`, arrays, tuples, nested
record fields, field access (`Transaction { ... }.value`), `const` values, test
`let`s and member transform bodies, without an extra block. The block forms
(`let t = { Transaction { ... } };`) remain valid and mean the same.

Before a braced control body (`if`, `match`, `for`), an exterior record literal
must be parenthesized: `match (Transaction { ... }) { ... }`, so its braces are
not read as the body. Delimited subexpressions need nothing extra:
`if isValid(Transaction { ... }) { ... }`. The same applies to a member default
immediately followed by its transform block: `m_t: Transaction = (Transaction { ... }) { ... }`.
Parentheses wrap a named literal only; there are no anonymous objects such as
`({ id: 1 })`, and `{}` (parenthesized or not) is an empty collection or a
record's default value (below).

**Default value:** `{}` where a record is expected (a member transform, a call
argument, a record field, a `return(...)`) is that record with every field at
its default: `0`, `false`, `""`, the zero address, an empty `Vec`, `none`, a
nested record's default and an enum's first variant (its payload at its
defaults). `in reset() => {}` resets a record member; on EVM and Lean the two
targets agree on the value. A route `let` has no type annotation, so
`let r = {};` does not name a record. `{}` as a map value is refused (X01)
outside a whole member reset.

## Enums

Sum types. Can be declared at top level or inside entities.

### Unit Variants

```cambrian
enum State { Created, Active, Completed, Cancelled }
```

### Variants with Data

```cambrian
enum Message {
    Transfer(u64),
    Approve,
    SetOwner(address)
}
```

### Match Expressions

```cambrian
pure fn state_code(s: State) -> u64 {
    match s {
        State::Active => 1,
        State::Created => 0,
        _ => 2
    }
}

// Destructuring data variants
pure fn transfer_amount(m: Message) -> u64 {
    match m {
        Message::Transfer(amount) => amount,
        Message::SetOwner(_) => 0,
        _ => 0
    }
}
```

A `match` must cover every variant or end with `_` (**V66**); arms after
`_` are unreachable (**V47**).

A bare identifier arm (`A => …`) is an enum-variant pattern when it names a
variant of the scrutinee's enum, and a catch-all binder otherwise. The
scrutinee's enum comes from a qualified sibling arm (`State::B`) or from the
declared type of a parameter, member, `^member` or record field; for a
`let`-bound local, qualify the arm (`State::A`), because a bare name there is
a binder. A binder names the scrutinee in its body (`n => n + 1`).

### EVM lowering: tagged-union enums

Solidity has no native sum type, so payload-bearing enums lower to a
**tagged-union struct** on the EVM target:

```solidity
// enum Action { Deposit(U256), Approve, SetOwner(address) }
enum Action_Tag { Deposit, Approve, SetOwner }
struct Action {
    Action_Tag tag;
    uint256 deposit_0;     // payload of Deposit at position 0
    address  setowner_0;   // payload of SetOwner at position 0
}
```

Field-naming convention:

- One **tag enum** `<Name>_Tag` with one variant per Cambrian variant
  (preserves source order; matches the discriminant assignment
  `match m_state { Tag::A => 0, Tag::B => 1, ... }`).
- One **struct** `<Name>` with a `tag` field plus
  `<lowercase_variant>_<positional_index>` fields, one per payload
  position across **all** payload-bearing variants of the enum (every
  `Action` value reserves slots for `Deposit`'s payload *and*
  `SetOwner`'s payload — the wasted slots default to zero values).

Constructors lower to struct literals with type-aware defaults:

```solidity
// Cambrian:  Action::Deposit(amount)
Action({ tag: Action_Tag.Deposit, deposit_0: amount, setowner_0: address(0) })

// Cambrian:  Action::Approve
Action({ tag: Action_Tag.Approve, deposit_0: 0, setowner_0: address(0) })
```

Matches dispatch on the `.tag` field; per-arm bindings read from the
matching payload field:

```solidity
if (action.tag == Action_Tag.Deposit) {
    // amount in Cambrian == action.deposit_0
} else if (action.tag == Action_Tag.SetOwner) {
    // addr   in Cambrian == action.setowner_0
}
```

Trade-offs:

- **Storage / calldata cost.** Every `Action` value carries a slot for
  *every* payload position of the entire enum. For two-variant payload
  enums this is fine; for very large enums prefer a discriminator
  union pattern instead.
- **Default initialisation.** The unused slots get type-aware defaults
  (`0` / `address(0)` / `false` / empty arrays), which means an
  uninitialised `Action` lands on the first-declared variant with
  zeroed payload — keep this in mind when designing the variant order.

See [`docs/EVM_GAPS.md`
§ 1.31](EVM_GAPS.md) for the design rationale, and
`contracts/enum_data.cam` for the canonical fixture. Validation
emits the informational warning **E08** at every payload-bearing
variant construction so users see the storage-cost trade-off without
the call being rejected.

### EVM lowering: `Option<T>`

`Option<T>` is **not** erased to `T`. It lowers to a tagged-union
struct, the same shape as payload-bearing enums, so `some(0)` is
distinct from `none` (and `some(address(0))` is distinct from
`none`):

```solidity
// Option<u64>
enum Option_uint64_Tag { None, Some }
struct Option_uint64 {
    Option_uint64_Tag tag;
    uint64 some_0;
}
```

Constructors and match:

```solidity
// Cambrian: none
Option_uint64({ tag: Option_uint64_Tag.None, some_0: 0 })

// Cambrian: some(v)
Option_uint64({ tag: Option_uint64_Tag.Some, some_0: v })

// Cambrian: match m_t { none => 111, some(_) => 222 }
(m_t.tag == Option_uint64_Tag.None ? 111 : 222)
```

`some(x)` binders read `m_t.some_0`. Nested options compose
(`Option<Option<u64>>` → `Option_Option_uint64` whose payload is
`Option_uint64`). Storage members of option type occupy their own
slot(s) and do not pack with a following scalar.

The carrier is declared where its payload is: at file scope for a program
record or enum (and for every other payload), inside the entity's contract for
the entity's own record or enum. An entity record that hides a program record
of the same name therefore gets its own `Option_<Name>` in its contract. A
source record or enum spelled like a carrier its scope declares or its contract
uses is refused (**E33**).

See the `Option` fixtures under `contracts/`.

## Message Context (`msg::`)

Available inside route bodies and member transforms (but NOT in pure functions or pure routes).

Every numeric context field is `U256`; storing one into a narrower slot needs an
explicit, checked `as` (`let now = msg::timestamp as u64;`), as any other narrowing
does.

| Field | Type | EVM lowering | Lean |
|-------|------|--------------|------|
| `msg::sender` | `address` | `msg.sender` | yes |
| `msg::value` | `U256` | `msg.value` | yes |
| `msg::timestamp` | `U256` | `block.timestamp` (same as `sys::now`) | yes |

## System Context (`sys::`)

Available inside route bodies and member transforms (but NOT in pure functions or pure routes).

| Field | Type | EVM lowering | Lean |
|-------|------|--------------|------|
| `sys::now` / `sys::timestamp` | `U256` | `block.timestamp` | yes |
| `sys::block_number` | `U256` | `block.number` | yes |
| `sys::chainid` | `U256` | `block.chainid` | yes |
| `sys::address` | `address` | `address(this)` | yes |
| `sys::balance` | `U256` | `address(this).balance` | in route bodies; not in a member transform (**X01**) |
| `sys::origin` | `address` | `tx.origin`. Use sparingly: same EOA-vs-contract caveats as in plain Solidity | yes: a top-level message comes from an externally owned account, so the origin is its sender; nested calls keep it |
| `sys::gasprice` | `U256` | `tx.gasprice` | no (**X01**) |
| `sys::basefee` | `U256` | `block.basefee` | no (**X01**) |
| `sys::blobbasefee` | `U256` | `block.blobbasefee` (EIP-4844) | no (**X01**) |
| `sys::gas_left` | `U256` | `gasleft()` | no (**X01**) |

On Lean, `sys::balance`, `sys::block_number` and `sys::chainid` are read from
the `World`, so a route that uses them takes the world as an argument.

## Standard library (`std::`)

Cross-target pure helpers live under the `std::` namespace (always in scope).
**Bare** calls such as `min(a, b)` or `sha256(data)` are no longer valid — use
`std::math::min(a, b)` and `std::crypto::sha256(data)`.

Strict typing: string↔number conversion is **never** implicit; use
`std::str::parse_*` (returns `Option<T>`; unwrap with `match` or a `pure fn` bridge) and
`std::str::format(fmt, ...)`. Aliases: `parse_uint` / `parse_int`.

```cambrian
match std::str::parse_u64(s, 10) {
    some(n) => n,
    none => 0,
}
```

Authoritative tables, migration rules, and implementation status:
[STDLIB.md](STDLIB.md).

## Phased Routes

### Problem

In the standard (unphased) model, all member transforms are computed from the
pre-route state and applied atomically, and all effects execute afterward.
This works for most contracts, but it cannot express a route that asks another
contract for a value and then updates state from the answer, or one that must
update state between two external calls.

### Solution: Named Phases

A route body can be partitioned into **named phases**. Each phase defines a boundary
where member transforms are applied and effects execute. Phases are ordered by their
declaration order in the route body.

```cambrian
entity Wallet {
    routes {
        #[factory_only]
        constructor() => []
        view balanceOf(owner: address) -> U256 => [
            return(m_supply)
        ]
    }
    m_supply: U256 {
        in constructor() => 0
    }
}

entity Vault {
    routes {
        #[factory_only]
        constructor(token_addr: Address<Token>) => []

        withdraw(who: address) => [
            fetch: [
                var bal = balanceOf(who) ~> m_token;
            ]
            act where bal > 0 : throw 401: []
        ]
    }

    m_token: Address<Token> {
        in constructor(token_addr) => token_addr
    }

    m_last_seen: U256 {
        in constructor() => 0
        in withdraw(who) => act: bal
    }
}
```

`fetch` captures the answer of `Token.balanceOf`; `act` checks it and stores it.

### Execution Model

For a route with phases P₁, P₂, ..., Pₙ:

```
for each phase Pᵢ (in declaration order):
    1. Guards: check the phase's `where` clauses against the entry state
    2. Compute transforms: for each member m with a transform at Pᵢ,
       compute new value using the entry state (all members see pre-phase state)
    3. Commit: update state atomically → state_Pᵢ
    4. Execute actions: `m` reads the entry state, `^m` reads state_Pᵢ
```

Members without a transform at phase Pᵢ carry forward their value from Pᵢ₋₁.
The entry state of Pᵢ is read fresh when Pᵢ begins, so it includes whatever an
outbound call of an earlier phase changed.

Every read in an action names one of the two versions, whatever it follows:
a value read after a send, a `deploy` or a route call is still the version the
phase began or committed with, not what the call left in storage.

**Target status.** EVM and Lean follow this on every route: both print routes from
the checked IR. On EVM a route whose action needs a storage-map entry's entry value
that cannot be read before the commit, or `^m` of a map after an outbound call, is
refused (**X01**; [`EVM_GAPS.md`](EVM_GAPS.md) § 1.38).

### Temporal References in Phases

Inside a phase's transforms, `m_a` refers to the pre-phase value (state_{P-1})
and `^m_a` refers to the post-phase value (state_P). This is the same semantics
as unphased routes, but scoped to the current phase.

```cambrian
m_a: u64 { in foo(b) =>
    update:   b              // m_a = old_value, ^m_a = b
    finalize: m_a + 1        // m_a = b (from "update"), ^m_a = b + 1
}
```

### Multiple Members Across Phases

```cambrian
m_a: u64 { in foo(b) =>
    s1: b
    s2: m_a + m_c     // m_a = b (from s1), m_c = post-s1 value
}
m_c: u64 { in foo(b) =>
    s1: m_a + m_c     // m_a = initial, m_c = initial (pre-s1)
    // s2: not defined → m_c keeps its s1 value
}
```

### Phase Declaration Rules

1. **Route body is the source of truth** — phases and their order are defined
   exclusively in the route body using `tag: [actions]` syntax.
2. **Transforms reference phases** — member transforms use `tag: expr` to
   specify which phase they belong to.
3. **Explicit empty phases** — a phase with transforms but no effects must
   still appear in the route body as `tag: []`.
4. **Backward compatibility** — a route without phase tags uses the current
   single-phase semantics. No changes needed for existing code.

### Validation Errors

| Situation | Error |
|-----------|-------|
| Transform uses tag not in route body | `unknown phase 'X' in route 'foo', known phases: A, B, C` |
| Route has tags, transform has no tag | `transform for 'm_a' in phased route 'foo' must specify a phase` |
| Route has no tags, transform has tag | `phase tag 'X' in transform, but route 'foo' has no phases` |
| Untagged action in phased route body | `untagged action in phased route 'foo'` |
| Route-level `where` references a `var` | `V27` — `where clauses on E.r cannot reference var '<name>'` |
| Per-phase `where` references same- or later-phase `var` | `V28` — `var '<name>' is not available at this point` |

### Var Capture and Cross-Phase Conditions (EVM)

On EVM, a phase action may capture the synchronous return value of an
external call into a `var`:

```cambrian
fetch: [
    var bal = balanceOf(who) ~> m_token;
]
```

The `var` is in scope from the moment its `~>` runs and persists through
all later phases of the same route invocation. Two places can read it:

1. **Member transforms tagged at a later phase** — already supported.
2. **Per-phase `where` clauses on a later phase**, written as
   `phaseName where (cond) : throw N : [ ... ]`:

```cambrian
withdraw(who: address) => [
    fetch: [
        var bal = balanceOf(who) ~> m_token;
    ]
    act where bal > 0 : throw 401: [
        // ...transforms and effects...
    ]
]
```

The condition lowers to a `require(...)` placed at the **top of the
phase block**, after the previous phase has fully run (so any earlier
`var` is already bound) and before this phase's transforms or effects.

Scoping rules:

- A per-phase `where` on phase Pᵢ may reference `var`s defined in
  **strictly earlier** phases (P₁ ... Pᵢ₋₁), entity members, route
  parameters, and constants.
- A per-phase `where` may **not** reference a `var` defined in the same
  phase Pᵢ or in any later phase Pⱼ (j > i). The validator emits **V28**
  if you try.
- A **route-level** `where` clause runs before any phase, so it may
  **not** reference any `var`. The validator emits **V27** with a
  remediation hint to move the check into a per-phase `where` on a
  later phase. Use route-level `where`s only for conditions over route
  parameters and pre-existing state.

### Reentrancy and Phase Boundaries (EVM)

For an **unphased** route, the EVM backend guarantees that all
member-update SSTOREs are flushed **before** any external call (`~>`).
This preserves the checks-effects-interactions pattern and lets you
write idiomatic unphased Cambrian without losing reentrancy safety.

A phase is still **atomic** for the values its actions observe. Every
action — a send's arguments, `if` conditions, `let`, `return`, `emit` —
reads the phase-entry value for `m` and the committed value for `^m`, even
after an outbound call (`~>`, `var … ~>`, `deploy`, `call`) has run. The EVM
backend commits the transforms first (CEI) and keeps each entry value it still
needs in an `_entry_<member>` local taken before the write; the committed
value of a member is the `next_<member>` local. A route like Uniswap `burn`,
which pays `mul_div(m_balances[this], bal0, m_total_supply)` in the phase
that zeroes both, therefore pays out the balance it started with.

A reentrant call can change storage while a phase runs. The phase does not
see that change; the next phase does, because its entry state is read fresh.

A storage map cannot be copied, so EVM evaluates an entry read of a map entry
(`m_balances[k]`, `m.exists(k)`, a pure fn over the map) before the commit.
The read must not be able to fail and may use only route parameters and values
bound in earlier phases. Inside an action loop (`for x in … => [...]`, not nested
in another) the read may also use the loop's own binders: EVM runs the loop's
iterations once more before the commit, keeps each such read in a memory array,
and the loop reads it back by position. There `xs[i]` under `for i in 0..xs.len()`
counts as unable to fail. A loop over a map the phase writes (`for (k, v) in
m.iter()`) iterates the map's entry keys and values, kept the same way. Otherwise
the route is refused (**X01**; see [Execution Model](#execution-model)).

When you reach for phases on EVM, you typically do so for one of two
reasons:

- You need a synchronous return value (`var x = msg(args) ~> dest`)
  that subsequent transforms or wheres depend on.
- You need an interleaving of effects with state changes that the
  unphased model cannot express.

Otherwise, prefer the unphased form. The fewer phases a route uses, the
easier it is to read and audit.

### Expressiveness

Any imperative program with N statements can be encoded as a phased route
with at most N phases (one phase per statement). This means:

- The phased model is **as expressive as imperative programming** for the subset
  relevant to smart contracts (bounded, no unbounded loops).
- In practice, contracts need 1–3 phases. The single-phase model (current syntax)
  covers the vast majority of cases.
- The phased model is a **strict generalization**: unphased routes are phased routes
  with exactly one anonymous phase.

### Phased execution on EVM and Lean

Phased routes still lower on `--target evm` (Solidity phase blocks with
SSTORE / CALL ordering) and `--target lean` (world-threaded phase
assemblers).

### EVM-target intrinsics (`evm::`)

The `evm::` namespace exposes EVM-specific primitives. They lower to direct
Solidity built-ins or precompile calls, and split into a *pure* group
(deterministic, no state read or write — usable inside `pure fn`) and an
*impure* group (reads live state / block context). Every intrinsic except
`ecrecover` returns `U256`: hashes and block hashes are widened to `uint256`
so they compose with Cambrian arithmetic.

| Intrinsic | Pure? | Solidity lowering |
|-----------|:-----:|-------------------|
| `evm::ecrecover(hash, v, r, s) -> address` | yes | `ecrecover(bytes32(hash), uint8(v), bytes32(r), bytes32(s))` (returns `address(0)` on a bad signature) |
| `evm::keccak256(x) -> U256` | yes | `uint256(keccak256(abi.encode(x)))` (same as `hashOf(x)`) |
| `evm::keccak256Packed(a, b, ...) -> U256` | yes | `uint256(keccak256(abi.encodePacked(a, b, ...)))` |
| `evm::sha256(a, ...) -> U256` | yes | `uint256(sha256(abi.encodePacked(a, ...)))` (precompile 0x02) |
| `evm::ripemd160(a, ...) -> U256` | yes | `uint256(uint160(ripemd160(abi.encodePacked(a, ...))))` (precompile 0x03) |
| `evm::balance(addr) -> U256` | no | `addr.balance` (also written `addr.balance` in a route) |
| `evm::codeSize(addr) -> U256` | no | `addr.code.length`. Lean: `World.codeSize`. A live instance of a program entity has that entity's runtime code, whose length is positive and otherwise unknown (an `opaque`), and any other address reads the environment (`foreign_code`, 0 in the fresh `World.default`). An init route Solidity runs inline in the constructor (no factory `initialize()`, because it has no non-identity parameters) sees no code at its own address. Not in a member transform (**X01**) |
| `evm::blockhash(n) -> U256` | no | `uint256(blockhash(n))` |
| `evm::encodeCall(selector, a, ...) -> bytes` | yes | `abi.encodeWithSelector(bytes4(uint32(selector)), a, ...)` (builds call data; does not call) |

The canonical fixture is the EIP-2612 `permit(...)` route in
`examples/uniswap-v2/ERC20.cam`, which combines `evm::ecrecover` and
`evm::keccak256Packed` with an `m_nonces: HashMap<address, u64>`
member to recover the signer of an EIP-712 typed-data digest. On Lean,
`evm::balance`, `evm::blockhash` and `evm::ripemd160` have no lowering
(**L16**); the other intrinsics do. Inside a `pure fn`, the impure intrinsics
(`evm::balance`, `evm::blockhash`, `evm::codeSize`) are rejected with **V4**; the
pure intrinsics in the table above are explicitly allowlisted.

> Prefer `std::crypto::sha256` for cross-target digests. On EVM-only call sites,
> `evm::sha256` remains available for explicit platform intent.

**Call data.** `evm::encodeCall(selector, a, ...)` returns the four big-endian
bytes of `selector` followed by the `abi.encode` of the arguments, the call data
of a function with that selector and those parameter types. The selector has
type `u32` (an untyped literal is checked against it). Arguments are integers,
`bool`, `address` / `Address<E>`, `bytes32`, `String`, `bytes`, and `Vec`s and
records of these; a record encodes as a Solidity struct (a tuple of its fields
in declaration order). Any other argument type (an enum, `Option`, a map, a
tuple, `bytesN` other than `bytes32`) is a **Y01** error on both
targets. In Lean the result is
`Cambrian.abiPackedNat 4 selector ++ Cambrian.abiEncodeTuple [..]`, built from
the same exact encoders as the hash inputs below, so proofs can state the bytes.

**Lean model.** The hashes stay opaque in Lean (no collision or injectivity
axioms), but they hash the same bytes as EVM:
`hashOf()` with no arguments hashes the empty encoding
(`keccak256(abi.encode())`). `hashOf(..)` and `evm::keccak256(x)` lower to
`Cambrian.keccakBytes (abiEncodeTuple [..])`, and `evm::keccak256Packed(..)` to
`Cambrian.keccakBytes` over the concatenated packed encodings. Integers, `bool`,
`address`, `bytes32`, `String`, byte literals, records and `Vec`s of these
encode exactly (records and arrays only in `abi.encode`). An argument whose
type has no exact encoder yet (an enum, `Option`, a map) makes the input a
`Cambrian.abstractEncoding` over the ordered source types and values. An
argument the Lean lowering cannot type (a local `let` or pattern binder) keeps
the per-arity opaque `Cambrian.hashOfN` / `Cambrian.keccak256PackedN` for that
call.

**SHA-256 in Lean.** `evm::sha256(a, ...)` hashes the same concatenated
`abi.encodePacked` bytes as `evm::keccak256Packed`. By default the hash is the
opaque `Cambrian.sha256PackedHost`. A project can opt into a computable model:

```yaml
lean:
  sha256: concrete   # default: opaque
```

With `concrete`, the call lowers to `Cambrian.SHA256.digest`, a SHA-256 written
from FIPS 180-4 in the emitted `Cambrian/Sha256.lean` (imported by the
Prelude; the module is emitted only under this setting). `digest` is
`@[irreducible]`, so proofs unfold it only on purpose, and `decide +kernel`
can evaluate it on concrete bytes. The setting affects only `evm::sha256`;
`std::crypto::sha256` keeps its own contract (**L13** on Lean). The length
field holds the bit length modulo `2^64`, so the digest is the standard one for
messages shorter than `2^61` bytes. No collision-resistance or injectivity
statement is made in either model.

## Address Calculation

Entity addresses are computed using `Entity.address(args...)` dot-syntax:

```text
// As destination in send
Transfer(amount) ~> Account.address(m_email, m_user_id)

// In from clause (separate syntax, uses entity name directly)
from Account(m_email, m_user_id) : throw 403
```

`addressOf(Entity.state(args...))` is an alternative spelling that goes
through the entity's state form. The two forms are byte-equivalent on every
target — `Entity.address(args)` and `addressOf(Entity.state(args))` lower
to the same address expression — so use whichever reads better in context.
`address_of Entity(args)` names the same address and is accepted in routes
too, wherever the target emits `CREATE2` addresses (otherwise **E16**).

### EVM target — deterministic addresses

On the EVM target, the backend lowers `Entity.address(args)` and
`addressOf(Entity.state(args))` to a `CREATE2` address derived from:

- the contract's deploy bytecode (with constructor args = `identity` fields),
- a per-deployer factory salt of `0`,
- and a fixed `CambrianFactory` address that the project also generates.

Because the factory's own address is itself deterministic and known at
generation time, every contract in the project can predict every other
contract's address from its `identity` fields. Singletons (entities with no `identity`
members) take no arguments: `GlobalRegistry.address()` is the same call
on every node.

The EVM backend also rewrites `from Entity(args)` checks to compare
`msg.sender` against the same `CREATE2` expression, so authentication
and addressing stay in sync.

## Deploy

`deploy Entity(args)` deploys a new instance of an entity from a route body.
The arguments are the target's `identity` members followed by the parameters
of its init route (**V32** checks the arity):

```cambrian
entity Child {
    identity m_id: u64

    routes {
        #[factory_only]
        constructor() => []
    }
}

entity Parent {
    routes {
        #[factory_only]
        constructor() => []

        spawn(id: u64) => [
            deploy Child(id)
        ]
    }
}
```

The new instance's address is `Child.address(id)`. Two deploys that produce the
same identity in one route are rejected (**V45**).

### EVM target — deploy via the auto-generated factory

The EVM backend auto-generates a `CambrianFactory`
contract per project. `deploy Entity(args)` lowers to a call into
that factory, which:

1. Performs a `CREATE2` deployment using the entity's `identity` arguments
   as constructor args (so the resulting address matches
   `Entity.address(args)`), forwarding any attached `value` to the new
   instance when `evm.allow_constructor_payable` is true (default;
   `create2(callvalue(), …)`). When false, deployment
   entrypoints are nonpayable and CREATE2 passes no value, and
2. Calls a generated `initialize(non_identity_args...)` function on the
   freshly-deployed contract for any non-`identity` constructor
   parameters.

`deployX` is **not** permissionless: only the factory **owner** (the address
that constructed `CambrianFactory`, used for bootstrap / tests) or addresses
previously deployed by this factory (`isDeployed[msg.sender]`) may call it.
EOAs therefore cannot occupy identity-only CREATE2 slots; child deploys go
through entity routes that the factory already knows.

The factory does not embed entity bytecode in its own runtime. Its
constructor stores each entity's creation code in immutable **code-page**
contracts (`__CamCreationCodePage`, at most 24,575 bytes each) and records
their addresses, the total length and the keccak. `deployX` / `predictX`
reassemble the code from the pages, check its length and hash, and hash or
deploy exactly those bytes, so addresses equal `Entity.address(args)` as
before. The factory runtime therefore stays under EIP-170 (24,576 bytes)
however large the entities are; e.g. the governor factory drops from
26,219 B to 7,532 B. The costs are a larger factory deployment (the pages
are created in the same transaction) and about 12k extra gas per
`deployX` for reading the pages. Each deploy's initcode (creation code plus
constructor arguments) is capped at the EIP-3860 limit of 49,152 bytes and
reverts with `CambrianFactory: initcode too large` beyond it. The factory's
own initcode must also fit that limit. The generated `foundry.toml` has a
`deploy` profile with the optimizer on, which roughly halves creation code:
build for deployment with `FOUNDRY_PROFILE=deploy forge build --sizes`, which
also checks both limits. Projects whose total entity code
exceeds the limit even optimized are not yet supported (deploying pages in
separate transactions is planned).

Unauthorized `CambrianFactory.deploy*` calls revert with the platform
string `throw(90001)`. In tests use **`expect throw platform::FactoryUnauthorized`** — not a
numeric literal (user route codes stay **&lt; 90000**; numeric
`expect throw` with N ≥ 90000 is **V72**). See [Platform throw
codes](#platform-throw-codes-90000).

`initialize()` is guarded by `require(msg.sender == _factory, "only factory")`
followed by `require(!_initialized, "throw(90004)")`
(`platform::AlreadyInitialized`), so callers cannot bypass the factory or
re-initialize an existing contract. Authors never write a hand-rolled factory.

In generated Foundry tests, `call constructor(args)` on the entity under test
lowers by its place in the body:

- the body's **first** init call is its bootstrap: `factory.deploy*` sent by
  the current caller, which is the test contract (the factory owner) by
  default, or `X` under `msg { sender: X }`. The factory refuses a non-owner
  `X` with `platform::FactoryUnauthorized`; an expectation never changes who
  deploys. The call lowers to nothing when `setUp()` already deployed the same
  arguments as the owner; its `expect state` / `expect <pred>` still run
  against that instance. `expect effects` / `expect return` on an init call,
  or a `msg { sender }` before it, keep the deploy per test (no `setUp`
  hoist);
- a first init call with `expect throw N` (any code except
  `FactoryUnauthorized`, e.g. a constructor `where … : throw N`) is a factory
  deploy into a fresh CREATE2 slot, so the suite does not hoist the shared
  deploy into `setUp()`;
- a **later** init call of an already initialized instance (after an earlier
  init call or `deploy x = Entity(...)`) with
  `expect throw platform::AlreadyInitialized` calls `initialize(args)` as the
  factory. A body's first init call cannot expect `AlreadyInitialized`.

Lean specs model the factory's owner check on the same calls. The owner is the
default caller (`MsgCtx.default.sender`). An init call that goes through
`factory.deploy*` while the sender may be someone else, after `msg { sender: X }`
or under a property `ctx { msg::sender: … }`, runs only when the sender is the
owner. Otherwise it fails with `platform::FactoryUnauthorized`. The re-init that
expects `AlreadyInitialized` is not guarded. Lean does not model the factory's
second admission path (a caller in its deployed set).

#### Factory deploy: `msg::sender`, init params, and mint recipients

**Constructor authority (EVM and Lean):** `constructor(...) from
owner : throw 700` checks the logical creator (the caller of `factory.deploy*`)
against the target's immutable `identity owner: address`. Likewise, `from
Registry(token) : throw 701` authorizes the predicted Registry identity, not
any contract in the factory's deployed set. The factory owner does not bypass
this check. It runs before registration/CREATE2 and is additional to the
factory's bootstrap/registered-caller admission check.

The supported forms
are an address identity member, or an in-program entity with exactly typed
identity-member arguments; alternatives share an explicit numeric throw code.
Mutable state, arbitrary constructor parameters/expressions, custom-error
payloads and implicit failure codes are rejected by **V75**. This restriction
is intentional: unsupported authorization must not silently lower to weaker
checks. Constructor `from` is deployment authorization, whereas ordinary route
`from` remains message-sender authorization. The init body still cannot use
`msg::sender` as a business recipient (V62 below).

Under factory CREATE2 deploy, the entity constructor receives only the
factory address (`address(this)` from the factory's perspective). The
generated `initialize(non_identity_args…)` runs immediately afterward with
`msg.sender` still equal to the factory (`require(msg.sender == _factory)`).

| Kind | Passed to `new` / `predict*` | Passed to `deploy*` / `initialize` |
| --- | --- | --- |
| Identity member | yes | yes (constructor immutables) |
| Init-route parameter (e.g. `holder`) | **no** (address-stable CREATE2) | yes |

Callers pass init-route values through the factory entry point, e.g.
`factory.deployToken(holder)`, which forwards them only to `initialize(holder)`.

**Do not use `msg::sender` in the init/constructor route** (member transforms
or route body) as a business recipient such as a mint beneficiary — under
factory CREATE2 deploy it names the factory, not the external deploy caller.
Declare an explicit constructor parameter instead (`constructor(holder: address)`
with `in constructor(holder) => holder`, or mint logic keyed on `holder`).

The validator emits **V62** when `msg::sender` appears anywhere in the
init-route body.

The init/constructor route must carry **`#[factory_only]`** (compile error
**V63** if missing; **V64** if the attribute appears on a non-init route).
The attribute documents that
initialization is factory-guarded (`initialize` accepts only
`msg.sender == _factory`).

```cambrian
routes {
    #[factory_only]
    constructor(holder: address) => []
}
```

The implementation and the emitted `interface IEntity` mark a route `payable`
when it is declared `accept` **or** when its body / transforms read
`msg::value`, so typed sends with `{ value: … }` compile. Internal
implementations (`private` routes, routes with map parameters) are never
`payable`.

### Lean target — deploy, transfer, and fail surfaces

The Lean `World` mirrors EVM CREATE2 / balance semantics for the abstract model:

- **Occupancy.** Each entity slot has a `{entity}_deployed : Identity → Bool`
  flag (under receiver resolution, below, it is derived from the live list
  `{entity}_live : List Identity`). `deploy Entity(args)` checks occupancy and **throws** (`platform::Create2Occupied`, 90002)
  on collision rather than overwriting — matching a second CREATE2 at the
  same salt.
- **Init params.** Non-identity constructor arguments are projected into the
  installed `State` via the target's init-route member transforms (e.g.
  `in constructor(initial) => initial` → `m_balance := initial`), matching
  EVM's factory `initialize(...)`. A spec `deploy x = E()` runs `E`'s init
  route too when it takes no arguments (`in constructor() => 1000`). A `deploy` whose init route is expected to throw
  leaves no instance, so the subject calls after it keep their target.
- **Raw transfers.** `~> dest with { value: V }` always fail-propagates
  (underfunded transfer throws `platform::InsufficientBalance`, 90003); there is no silent
  `toOption.getD` recovery.
- **Calls outside the program.** A call to an `extern entity` route, a
  message to an `Address<E>` whose identity is not known statically, and a raw
  `~> dest` to an address that is not an in-program entity go through one total
  `Cambrian.Generated.Host` (`Cambrian/Generated/Host.lean`): a structure with
  one function per such call (`host.<E>_<route>`, `host.raw`), taking the world
  after the caller's call-log entry and value transfer, the callee's message
  (`sender` is the caller, `value` the call value) and the destination, and
  returning any world and return data, or a revert. The caller is a fail
  surface. A route that can reach such a call, directly or through in-program
  calls, takes `(host : Cambrian.Generated.Host)`; a test, property or invariant
  that calls one states `∀ (host : Host), Host.Respects host → …`. A program
  that never calls out gets no host at all. Calls to in-program entities at a
  known address keep running their real routes.
- **Receiver resolution.** A message to an `Address<E>` of an entity of the
  program, and a raw `~> dest` to an address that is not a static
  `E.address(..)`, look `dest` up in the World at run time. The World then
  keeps, per entity, the list of live instances (`{entity}_live`, appended on
  install) with `World.claimed w dest` (some live instance has that address)
  and `World.resolve<E> w dest` (the one live `E` instance at `dest`, when no
  other live instance shares the address):
  - the address of exactly one live `E` instance runs `E`'s real route, with
    the callee's message; a raw transfer with a value and no calldata runs the
    payable entry route (`receive`, else `fallback`) of the live instance, as
    the static path does;
  - any other address held by a live program instance (another entity's, a
    shared one, a raw transfer with calldata, or a send kept on the host, next
    item) is program code the model does not run: `host.<E>_<route>_inProgram`
    or `host.rawInProgram`, always constrained as `havoc_all`, whatever
    `lean.external_calls` says;
  - an address no live program instance holds is foreign code: `host.<E>_<route>`
    or `host.raw` under the project's summary.

  A send that would close a cycle between entities (`A` reaches `B` and `B`
  reaches `A`, through any sends or deploys) is not resolved: it stays on the
  host as above, so the entities' routes are not merged into `partial def`s.
  Instance addresses are opaque CREATE2 values, so the comparisons a resolved
  call makes need the scenario's addresses to be distinct; the generated
  statements assume exactly that (next item), never `addressCollisionFree`,
  which is false when identities are wider than 160 bits and so would make
  any statement vacuous.
- **Address premises of generated statements.** Where a `test`, `property` or
  `invariant` statement binds an instance's identity (the subject's `inst`,
  unless the body deploys the subject itself, and each `deploy`), it assumes
  that instance's address differs from zero, from every address literal of the
  scenario (in any position) and from the instances bound before it:

  ```lean
  let tok_inst : ERC20.Identity := {}
  Cambrian.AddressPremise (ERC20.address tok_inst) (0 : Cambrian.Address) →
  Cambrian.AddressPremise (ERC20.address tok_inst) (2561 : Cambrian.Address) →
  …
  tokB_inst ≠ tokA_inst → Cambrian.AddressPremise (LoanToken.address tokB_inst) (LoanToken.address tokA_inst) →
  ```

  `Cambrian.AddressPremise a b` is `a ≠ b` (simp lemma
  `Cambrian.addressPremise_iff`). `decide` evaluates `AddressPremise a b → goal`
  goal-first, so a statement whose goal never compares the opaque addresses is
  still closed by `decide`. A refutation, however, has to assume the premises:
  it is stated as `premises → ¬goal`, not `¬statement`, because no premise
  about an opaque address can be proved. A scenario with one instance and no
  address literal gets no premise (its only one would be the zero premise).

  Two instances of one entity get a premise conditional on their identities
  differing, and none when their identity terms are equal, so a scenario that
  deploys one identity twice is not made vacuous. Property and invariant
  parameters are not constrained: `∀ a : address` still covers a contract's own
  address (write `assume` to exclude it). Addresses computed at run time (call
  results, hashes) are not covered; a proof comparing one with an instance
  address adds its own hypothesis.

  The generated Foundry test (project mode, where the factory predicts CREATE2
  addresses) asserts the same pairs that EVM itself does not guarantee:
  `assertTrue(_cambrianFactory.predict<E>(…) != address(uint160(<literal>)), "address premise: …")`
  for each literal, and the same against each earlier instance of another
  entity. A failing `address premise` assertion means a Lean premise is false
  on EVM and the Lean theorem for that scenario is vacuous: typically a
  literal that is some instance's real CREATE2 address. Pairs of one entity
  and zero are not asserted: only a keccak collision falsifies them.
- **`lean.external_calls`.** The project chooses how the host may behave; `Host.Respects` is the
  conjunction of the choices:

  ```yaml
  lean:
    external_calls:
      default: havoc_all          # everything not listed below
      raw_transfers: havoc_others # raw `~> addr` to an unknown address
      routes:
        Token._: havoc_others     # every route of `Token`
        Oracle.price: nondet      # one route
        Bridge.withdraw: unreachable
  ```

  | Summary | The callee may | Constraint in `Host.Respects` |
  |---|---|---|
  | `havoc_all` | reenter, change any storage and balance, return anything or revert | only the shared one below |
  | `havoc_others` | change other contracts; not this program's storage; not lower the caller's balance | `w'.storage = w.storage ∧ w.balances ctx.sender ≤ w'.balances ctx.sender` on success |
  | `nondet` | change nothing; return anything or revert | `w' = w` on success |
  | `unreachable` | not be called | the host reverts with platform code `90006`, so a theorem whose trace reaches the call fails |

  Under every summary but `unreachable`, a successful call only appends to the
  ghost logs: events, and calls at the callee's depth or deeper
  (`WorldState.AppendsTo`), so `expect effects` keeps its exact meaning. The host
  may revert under every summary, so a `test` asserting that a call which leaves
  the program succeeds cannot be proved; a statement about what happens when it
  succeeds can.

  The most specific key wins: `Entity.route`, then `Entity._`, then
  `raw_transfers` (raw transfers only), then `default`. Without any of them a
  `view` route gets `nondet` and everything else `havoc_all`. `Entity` is an
  `extern entity` or, for an `Address<E>` call of unknown identity, a program
  entity; a summary constrains foreign code only, since program code reached
  at run time either runs or goes to an `_inProgram` field. **F8** checks the keys and summaries and warns on `nondet` over a
  route that is not a `view`.
- **L9 / L11.** Capturing a failing same-entity route without a fail surface,
  or fire-and-forget self-send to a failing route, is rejected by the
  validator and forced codegen emits a non-compiling `-- L9:` / `-- L11:`
  sentinel (not `Cambrian.exceptGetD`). Nested `call` wrappers auto-promote
  to fail-mode (they bind with `←`).
- **Failure codes.** A failing route returns `.error c` with `c : Cambrian.ThrowCode`:
  `ofNat N` for `throw N` and the platform codes above, `panic C` for checked
  arithmetic (`0x11` overflow / underflow, `0x12` division by zero, `0x32` index out of
  range), and `custom "Name" args` for `throw Name(args)` and for `where` / `from`
  clauses that throw a declared error. `args` is the exact payload as a flat
  `List Cambrian.ErrorArg`: each scalar is one item (`unsigned width n`, `signed width i`,
  `fixedBytes size n`, `address a`, `boolean b`, `text s`, `bytes bs`), a record is
  `record "Name" fieldCount` followed by its fields, a `Vec` is `list length` followed by
  its items, an enum value is `variant "Enum" index` followed by its payload, and an
  `Option` is `optionNone` or `optionSome` followed by the value. Two failures are equal
  exactly when they are the same error with the same arguments. An error whose
  parameter Lean cannot compare (a `HashMap`, a tuple, a recursive type) is rejected
  with **L18**.
- **`inst.address`.** Lowers to `(<E>.address inst)` — the same CREATE2 helper
  as `Entity.address(args)` and `sys::address`.

### Lean target — `sorry` policy

Cambrian generates Lean **theorem statements** for `test` / `property` /
`invariant`; this repository does **not** prove those main goals.

| Placement | Policy |
|-----------|--------|
| Main theorems / lemmas in `*Spec.lean` | `sorry` in the proof body is **expected** (`:= by sorry` or a ladder ending in `\| sorry`) |
| `def`s, terms, other non-proof contexts | **No `sorry`** — fail closed instead of planting a hole in model code |
| Small helper lemmas (reflection, simp support) | May carry **real, simple, often auto-generated** proofs |

`lean: { proof_helpers: false }` forces statement-only `:= by sorry` on main
theorems. Numeric overflow modelling is selected with `lean.numerics`
(`nat` default, `overflow-wrap`, or `overflow-panic`) — see
[Lean numerics](#lean-numerics-leannumerics) under Expressions.

## Upgradeable entities (EVM)

An entity can be deployed behind a proxy so that its code can be replaced while
its address and state stay. This is opt-in per entity, in `project.yaml`, on
target `evm` only:

```yaml
evm:
  allow_constructor_payable: false   # required: a proxy is deployed without value
  uups_entities: [Vault]             # attested policy: evm::upgradeTo
  erc1822_entities: [Ledger]         # ERC-1822 policy: evm::upgradeToAndCall
  implementation_initial_state:      # optional, see below
    - { entity: Vault, member: m_generation, value: 18446744073709551615, emit: Generation }
```

**Proxy.** `CambrianFactory.deploy<E>` creates `__CamProxy_<E>` with CREATE2
instead of the entity contract. The proxy is an ERC-1967 proxy with no admin
and no functions of its own: it stores the implementation address in the
ERC-1967 implementation slot (`0x3608…2bbc`) and delegates every call to it.
State lives in the proxy's storage. The factory deploys one implementation of
each upgradeable entity in its constructor (`initialImplementation(keccak256("<E>"))`);
every new proxy starts with it. `predict<E>` and `from <E>(…)` checks hash the
proxy's creation code, so an entity's address does not depend on its
implementation and does not change when it is upgraded.

**Storage and construction.** In an upgradeable entity, `_factory` and the
identity members are storage variables (not immutables), bound once when the
proxy is created. The authored constructor runs as the *bootstrap*, a function
the factory calls once on the new proxy: `initialize(…)` under the attested
policy, `__cam_bootstrap(…)` under ERC-1822 (so `initialize` remains free for an
ordinary ERC-1822 route). The implementation contract's own constructor only
locks the implementation (its bootstrap can never run there) and writes the
`implementation_initial_state` values: unsigned integer members set in the
implementation's storage only, optionally with an event of one parameter of the
member's type. Proxies never see these values; a typical use is a version lock
(`u64::MAX` in the implementation, `0` in every proxy).

**Upgrade actions.** A route of an upgradeable entity upgrades with one action:

| Action | Policy | Checks before the switch |
|--------|--------|--------------------------|
| `evm::upgradeTo(target: address, expectedCodeHash: bytes32)` | attested (`uups_entities`) | the call runs through the proxy; the proxy is bootstrapped; `target` has code, its code hash is `expectedCodeHash`, its `proxiableUUID()` is the ERC-1967 slot, and its storage-layout fingerprint equals this one |
| `evm::upgradeToAndCall(target: address, data: bytes)` | ERC-1822 (`erc1822_entities`) | the call runs through the proxy; `target` has code and its `proxiableUUID()` is the ERC-1967 slot. Then `data`, when non-empty, is delegated to the new code (a migration); its revert reverts the upgrade |

`expectedCodeHash` also accepts a `U256`. Both emit `Upgraded(address)`
(ERC-1967). Neither needs a `use` import.

**Who may upgrade is the route's own guard** (`where`, `from`): the compiler adds
no owner, admin or factory bypass. It does put a proxy check at the entry of
every route that contains an upgrade action, before the route's guards, so an
upgrade route called on the implementation contract directly reverts
(`UpgradeNotProxy`).

```cambrian
entity Vault {
    identity m_id: u64
    routes {
        #[factory_only] constructor(admin: address) => []
        upgrade(target: address, codeHash: U256)
            where msg::sender == m_admin : throw Unauthorized() => [
                evm::upgradeTo(target, codeHash)
            ]
    }
    m_admin: address { in constructor(admin) => admin }
}
```

**Storage-layout fingerprint (attested).** `camStorageSchema()` returns
`keccak256` of a canonical text: for every storage variable, its slot, offset,
size, kind (value, mapping, array, struct), name and type, in layout order
(`_factory` first, then the members and their map sidecars, `_initialized`
last), followed by the fields of every record and the variants of every enum
those types reach. Events, errors, constants, routes and the entity's name do
not enter it. The match is exact: adding, removing, reordering, renaming or
retyping a member refuses the upgrade (`UpgradeIncompatibleStorage`). The
fingerprint attests the compiler's declarations; it does not protect against a
malicious target, which is what `expectedCodeHash` is for.

Before the 0.2.0 release the fingerprint counted an `Option<T>` member as one 32-byte value,
although solc stores a struct of a tag and the value (two slots for `U256`, one
shared slot for `u8`). An attested entity with such a
member therefore has a different fingerprint from later compilers: an upgrade
from a deployment made with such a build to the same source is refused with
`UpgradeIncompatibleStorage`, even though the Solidity storage did not move.
The same holds for an attested entity whose own record or enum has the name of
a program type that one of its members reaches through a program record: the
fingerprint used to describe the entity's type in that place. The hidden type is
listed as `program.<Name>` now. It also holds for an attested entity with a
member wider than 255 bytes (a record of eight `U256`, for example), whose size
the fingerprint used to give as 255.

**Errors.** Every revert of the proxy machinery is a custom error of
`I__CamUpgradeable`: `UpgradeOnlyFactory`, `UpgradeMissingImplementation`,
`UpgradeNotProxy`, `UpgradeDelegatedUUID`, `UpgradeIdentityBound`,
`UpgradeInvalidTarget(address)`, `UpgradeUnsupportedUUID(bytes32)`,
`UpgradeNotInitialized`, `UpgradeCodeHashMismatch(bytes32, bytes32)`,
`UpgradeIncompatibleStorage(bytes32, bytes32)`, `UpgradeCallFailed`,
`UpgradeNonPayable`.

**Reserved names** (in an upgradeable entity, E32): the route `proxiableUUID`,
and under the attested policy `initialize` and `camStorageSchema`. The names
every EVM contract declares (`_factory`, `_initialized`, `_cam_*`, `__cam*`,
entity names starting with `__Cam`) are E33 in every program; see
[Solidity-reserved name mangling](#solidity-reserved-name-mangling). Identity
members must be one static ABI word (an integer, `bool` or an address).

**Tests.** Generated tests deploy through the factory and so run behind the
proxy; `with { … }` / `init { … }` pins write proxy storage; a re-`initialize`
targets the bootstrap. An invariant check that needs the test-only harness
contract installs it as the proxy's implementation. Upgrade targets in
hand-written tests are plain `new <V2>()` deployments.

**Lean** has one code version per entity: an upgrade action is refused (L21),
and the `evm.*` upgrade settings have no effect on a Lean project.

Rules: F9 (settings), E32 (actions and names), L21 (Lean); operand types are
checker errors (Y01).

## Comments

```cambrian
// Line comment (only style supported)
```

## Keywords

```text
pure fn entity record enum const macro routes type library using
if else let in as match for init accept identity deploy private call use
where throw return with emit event error extern
view from some none array skip assume bound construct derived track
test fuzz property invariant expect panic effects exclude ctx registry
onBounce rescue recover
true false
```

## Operator Precedence (lowest to highest)

| Level | Operators | Associativity |
|-------|-----------|---------------|
| 1 | `\|\|` | Left |
| 2 | `&&` | Left |
| 3 | `\|` (bitwise) | Left |
| 4 | `^` (bitwise xor) | Left |
| 5 | `&` (bitwise and) | Left |
| 6 | `==` `!=` | Left |
| 7 | `<` `<=` `>` `>=` | Left |
| 8 | `<<` `>>` | Left |
| 9 | `+` `-` | Left |
| 10 | `*` `/` `%` | Left |
| 11 | `!` `-` `*` (unary) | Prefix |
| 12 | `.field` `.method()` `[index]` `as Type` | Left (postfix) |

## Transpiler CLI

```
cambrian-transpiler <input.cam> [-o <output_dir>] [--dump-ast] [--source-map] [--target evm|lean]
```

| Flag | Description |
|------|-------------|
| `-o <dir>` | Output directory (default: `build/<entity_name>-entity/`) |
| `--dump-ast` | Print parsed AST in readable Cambrian format and exit |
| `--source-map` | Emit `.cam.map` JSON alongside generated code |
| `--target` | Compilation target: `evm` (default) or `lean` |
| `--check` | Parse and validate for the target; write no files |
| `--check-lean` | After emitting a Lean project, run `lake build` |
| `--diagnostic-format human\|json` | Diagnostic output format (default `human`) |
| `--max-errors N` | Cap on recovered parse diagnostics (default 32) |
| `--project <yaml>` | Multi-file project (`sources:`, `target:`, …) |
| `--version [--json]` | Print the compiler build identity |

### Generated output

**EVM** (`--target evm`): a flat Solidity contract per entity (`^0.8.24`) plus
Foundry tests when the sources contain `test` / `fuzz` / `invariant`. The
output includes `CambrianFactory`; constructors are split into a
deploy-time stub + factory-guarded `initialize()`.

**Lean** (`--target lean`): a Lake project — `Cambrian/Prelude.lean`,
`Cambrian/Generated/<E>.lean`, `<E>Routes.lean`, `World.lean`, `<E>Spec.lean`,
plus `Pure.lean` and `Host.lean` when the program needs them.

**Init semantics:**
- If an entity defines an `init` route, other routes require initialized state.
- If an entity has **no** `init` route, it is ready after deploy with defaults.

### Source maps

`--source-map` emits JSON mapping generated lines back to `.cam` lines.

---

## Codegen Mapping Summary

This snapshot emits **Solidity** (`--target evm`) and **Lean** (`--target lean`).
EVM-specific lowering is documented in the subsections above (tagged-union
enums, CREATE2, `payable` auto-detection). Lean layout is listed above under
Codegen targets; the `sorry` policy under [Lean target — `sorry`
policy](#lean-target--sorry-policy).

### Solidity-reserved name mangling

A Cambrian identifier that collides with a Solidity keyword or
built-in (`bytes`, `string`, `address`, `bool`, `uint`, `int`, `now`,
`type`, `function`, `receive`, `fallback`, `mapping`, `enum`, ...) is
auto-mangled with a single leading underscore at every declaration and
use site by `sol_sanitize_ident`. The mangling
is symmetric: the entity author keeps writing the natural Cambrian
name (`receive`, `bytes`, ...) and the EVM backend rewrites both the
declaration and every reference to `_receive`, `_bytes`, ... so the
generated Solidity compiles without surprises. The mangling never
touches the AST or other backends — it lives entirely inside the EVM
codegen layer.

Every Solidity name is distinct from every other name in its scope, so a
program whose names are unique in Cambrian keeps them unique in Solidity:

- **Parameters and locals.** The underscore form is a preference, not a
  guarantee: when it is already taken (a parameter `_after` next to
  `after`, a parameter named like a member), the name takes the first free
  numeric suffix (`_after_1`). A route's signature and body use the same
  spellings. Test, fuzz and invariant locals and parameters follow the same
  keyword rule.
- **Record fields** keep their name unless it is a Solidity reserved word or
  type name (`after`, `bytes32`, `fixed128x18`), which becomes
  `__cbr_field_<name>`. Builtins such as `msg` stay, since a struct field
  cannot shadow them; `this` and `super` are escaped, as Solidity refuses them
  everywhere. Payload-enum fields are `<variant>_<i>` with the variant
  lowercased, or the exact variant name when two variants differ only in case.
- **Event and error parameters** follow the same rule with the underscore form
  (`after` becomes `_after`): their names are part of the ABI, so one that
  Solidity accepts, such as `msg`, is never changed.
- **Compiler helpers** at file scope (`_toUint64`, `_wadd`, `_camI2U`,
  `_cam_std_min`, `__cam_const_<Entity>`, ...) keep their names unless the
  program declares a file-scope name (pure fn, entity, library, record, enum,
  event, error) spelled the same; the helper then becomes
  `__cbr_helper<name>` and the source declaration keeps its meaning.
- **Hidden types.** An entity's record or enum hides the program type of its
  name inside its contract, not in the fields of a program record. Where the
  contract has to name the hidden type, the file imports itself
  (`import "./<file>.sol" as _cam_file;`) and writes `_cam_file.<Name>`; other
  files have no such import.
- **Foundry tests.** Test and fuzz functions whose names sanitize alike get a
  numeric suffix (`test_pre_fix`, `test_pre_fix_1`), as do multi-instance
  invariant action wrappers (`a.b_c` and `a_b.c`). A route spelled like a
  keyword is called under its mangled name.

The `__cbr_` prefix is reserved for the compiler (N4), so none of these
spellings can meet a source name.

Names the EVM output declares for itself are refused instead (**E33**, EVM
target only), since renaming them would change the deployed contract's
interface:

- at file scope (an entity, extern entity, record, enum, type alias, library,
  pure fn, event or error): `CambrianFactory`, `ICambrianFactory`, names
  starting with `__Cam`, `I<Entity>` and `<Entity>Test` for an entity of the
  program, generated invariant contract names (`Invariant_*_Test`,
  `*Handler_*`, `*_CamHarness`), and the names every generated test imports
  from forge-std (`Test`, `TestBase`, `Vm`, `VmSafe`, `console`, `console2`,
  `safeconsole`, `StdAssertions`, `StdChains`, `StdCheats`, `StdConstants`,
  `stdError`, `StdInvariant`, `stdJson`, `stdMath`, `StdStorage`,
  `stdStorage`, `StdStyle`, `stdToml`, `StdUtils`), and, in a program with
  tests, fuzz blocks, properties or invariants, the types forge-std's `Test`
  declares in the base contracts every generated test contract inherits (`Chain`, `ChainData`, `Receipt`, `RawReceipt`, `ReceiptLog`,
  `RawReceiptLog`, `Tx1559`, `RawTx1559`, `Tx1559Detail`, `RawTx1559Detail`,
  `TxLegacy`, `TxDetailLegacy`, `AccessList`, `EIP1559ScriptArtifact`,
  `RawEIP1559ScriptArtifact`, `TxReturn`, `Account`, `AddressType`,
  `FuzzSelector`, `FuzzArtifactSelector`, `FuzzInterface`);
- in an entity (a member, route, constant, record, enum, event or error):
  `_factory`, `_initialized`, names starting with `_cam_`, `__cam`,
  `_camSelf` or `_CAM_`, `<map>_exists` / `<map>_keys` / `<map>_keys_index` /
  `<map>_inner_exists` of a map member, `<vec>Length` of a `Vec` member, and
  `initialize` when the entity is not upgradeable and its constructor takes
  arguments (the generated `initialize` applies them);
- for a parameter of a route or pure fn: names starting with `_cam_`, `__cam`,
  `_camSelf` or `_CAM_`, which would shadow the compiler's helper or temporary
  of that name inside the function.

### Lean name hygiene

The Lean output keeps every source name apart from
Lean's keywords, from the names Lean declares itself, and from the names the
generated code binds, so a program whose names are unique in Cambrian builds
in Lean without renaming anything in the source:

- **Keywords.** A field, parameter or local spelled like any Lean token
  (`until`, `exists`, `seal`, `repeat`, `end`, …) takes a trailing `_`; a
  route, member transform or other declaration is quoted (`«seal»`). A source
  name that already has the escaped shape (`until_` next to `until`, `s_p`
  next to `s`) takes a trailing prime, which no Cambrian identifier contains.
- **Generated binders.** Routes bind `s`, `w`, `inst` and `ctx`; a source
  binder of that name becomes `s_p`, … . Inside an invariant specification an
  action parameter, `track` binding or check `let` named like a generated
  binder or helper (`inst_<role>`, `sender_idx`, `senders`, `default`,
  `trace`, `acc`, `accInit`, `accUpdate`, `finalAcc`, `runTrace`,
  `traceValid`, `stepValid`, `step`) takes a trailing prime (`acc'`), so the
  generated step, trace and `trace::` accessors always read their own values.
- **Enum variants.** A variant written with a capital keeps the lowered
  spelling (`Pending` → `pending`), quoted when it is a keyword (`Match` →
  `«match»`) and unchanged when it would be a name Lean declares for every
  inductive type (`Rec`, `CasesOn`, `OfNat`, …). Any other variant (`foo`)
  takes a trailing prime, so `Foo` and `foo` stay distinct.
- **Multi-instance invariant actions.** `a.b_c` and `a_b.c` both spell the
  `Action` constructor `a_b_c`; the later one takes the first free numeric
  suffix (`a_b_c_1`), as its Foundry wrapper does.
- **Program-scope types.** Program-scope records and enums live in the
  namespace `Cambrian.Generated.Types`, so `Ordering`,
  `Stream` and other names Lean already declares at the root are free. A
  program-scope type alias names program-scope types even inside an entity
  that declares a local type of the same name.
- **Entity modules.** An entity's modules are
  `Cambrian/Generated/<E>{,Routes,Spec}.lean`. When one of these would equal
  another generated file ignoring case (`P` and `p` on a case-insensitive file
  system, an entity `PRoutes` next to `P`, an entity named like a generated
  module such as `World` or `Pure`), the later entity's modules use the first
  free `<E>_<k>`. Its `World.Storage` field (`p`, `p_deployed`) likewise takes
  the first free `<field>_<k>` when it collides with another entity's, with an
  entity name, or with the structure constructor `mk`. Lean namespaces keep the entity name.

### `payable` auto-detection (EVM)

The EVM backend automatically tags a route as `payable` when any of
the following reads `msg::value`:

- the route body itself (any action, including `let` initialisers and
  the destination / args / options of a send),
- one of the route's `where` clauses (its condition or the arguments of
  its error),
- a member transform fired by the route (transitively — the analyser
  walks each `in <route>` body),
- a macro called from any of the above.

The user never writes `payable` explicitly;
the `accept` modifier is the cross-target opt-in for cases where the
route doesn't read `msg::value` but still needs to receive native
asset (e.g. a no-op `deposit()`).

**Entity constructors:** by
default the synthesized Solidity `constructor` is `payable` so deploy
sites may attach `value:`. Projects that must not accept
ETH on construction (e.g. Slither `locked-ether` on rehearsal ERC-20
tokens) set an explicit policy in `project.yaml`:

```yaml
evm:
  allow_constructor_payable: false   # default true when absent
```

When `false`, constructors omit `payable` and the auto-generated
`CambrianFactory` deployment entrypoints (including their interface) are
nonpayable. CREATE2 omits the value option entirely: even `value: 0` is invalid
for a nonpayable Solidity constructor. Nonzero incoming value is rejected,
not retained by the factory. This is the designer's choice — the transpiler does not
infer it from program shape.

A factory deploy attaches its value to the constructor, and the factory then calls
the non-payable `initialize` for the constructor's other arguments. When the init
route (its body, transforms or `where` clauses) or a member default reads
`msg::value`, the constructor keeps the deployment's value in a private immutable
(`__cam_constructorValue`) and `initialize` reads that, so init code sees the value
the deploy attached. With a non-payable constructor it reads `0`.

---

## Testing

Cambrian has a built-in test language written alongside contract code in
`.cam` files. On `--target evm` it lowers to Foundry (`forge test`). On
`--target lean` it lowers to theorem statements in `<E>Spec.lean`.

### Syntax

```text
test "test name" for EntityName with { field: value, ... } {
    // optional context setup
    msg { sender: 0x000000000000000000000000000000000000a11c, value: 100 }
    sys { now: 1000 }

    // variable bindings
    let x = 42

    // call a route
    call routeName(arg1, arg2)

    // assertions (must follow a call)
    expect state { m_field: expected_value }
    expect throw 100
    expect return 42
    expect effects [~> 0x000000000000000000000000000000000000b0b0, ..]
    expect effects []                             // no effects asserted
}
```

### Init route and `msg { sender }` ordering

The body's first `call constructor(…)` (or init route call)
deploys the subject through `CambrianFactory.deploy*`, called by the sender in
force. The factory admits only its owner, the test contract, so a
`msg { sender: X }` before that call makes it fail with
`platform::FactoryUnauthorized` before the init route runs. The init route
cannot read `msg::sender` there anyway (V62): pass the account as an argument
and set the sender after the first init call.

```cambrian
test "holder transfers" for Token {
    call constructor(holder, INITIAL_SUPPLY)
    msg { sender: holder }
    call transfer(bob, 10)
}
```

The validator refuses a sender in force for that deploy with **V81**, unless the
call expects `throw platform::FactoryUnauthorized` (the test of the factory
guard). Every init call deploys until one is not expected to throw: after
`call constructor(…)` / `expect throw N`, the next init call is again a deploy.
An init call after a successful one (a re-init expecting
`platform::AlreadyInitialized`), or after `deploy x = Entity(…)` of the subject,
is not. There is no step that resets the sender to the test contract, so a body
that tests the guard and then deploys must be split in two.

### Typing of specification expressions

Every expression in a `test`, `fuzz`, `property` or `invariant` follows the same type
rules as a route body (Y01–Y05, X01 on EVM and Lean), against the type its position
fixes: a `call` argument the parameter of the route it calls (on the subject, or on the
peer `call peer.route(..)` names), a `deploy` argument the init route's parameter, a
`with` / `init` pin and an `expect state` value the member (through the lens path),
`expect return` the called route's result, a `msg { … }` / `ctx` pin the context field,
and `assume`, `skip if`, an `expect` predicate and an invariant `check` `bool`. Names are
the body's `let`s (an untyped literal takes its type from its first typed use; in a
`test` or `fuzz` derived from a property, from its first typed use in the property, even
an `assume` the derived `test` drops),
parameters, peers (`deploy` bindings and invariant instances, as `Address<E>` values),
`result`, and the subject's members, which read the contract's state at that step
(`peer.m` reads a peer's). In an invariant, a route of the subject called by name
(`totalSupply()`), a peer route (`v.balanceOf(a)`) and a `derived` query take their
declared parameter and result types. A pin of an `extern entity` address takes the
checked cast (`m_asset: tok as Address<VaultAsset>`). A `with` / `init` pin may name one of the
body's leading `let`s (before any other step): the pin reads its value, and a typed `let`
keeps its declared type (`let cap: u64 = 7` … `with { m_cap: cap }`).

Also typed: `expect effects` elements (a send's destination is an `address`, its
arguments the resolved message's parameters; a deploy's arguments the identity values,
then the init route's), `expect throw Error(args)` against the error's parameters,
`trace::length` / `trace::count(r)` (`U256`) and `trace::lastWas(r)` (`bool`) in an
invariant, and a map-literal pin `{ k => v }` (keys against the map's key type, after the
body's `let`s, which the harness writes first). On Solidity the Foundry harness prints
every specification expression from this typed form; one it cannot print, or a form the
checker does not type (`cam_encode`, `address_of`), is **X01**. An invariant `check`
the test contract cannot read (a whole member map: a fold over it, a `pure fn` taking it)
runs inside its entity instead, in a test-only harness subclass (see Invariants).

### Test call context (Foundry)

Inside a `test` / `fuzz` / `property` body, `msg::*` and `sys::*` describe the
step's actual call, the same way they do inside the route:

- `msg::sender` is the caller of the subject call: the test contract
  (`address(this)`) by default, or `X` while `msg { sender: X }` is in force.
- `sys::address` is the subject contract. Before the subject is deployed (a
  body whose first step is `call constructor(…)`), it is the factory's
  predicted address for the authored instance. `sys::balance` is the
  subject's balance.
- After a successful `deploy x = E(…)` of the subject entity `E`, the subject
  is `x`: unqualified calls, `expect state`, member reads and `sys::address`
  refer to it until the next such deploy. A deploy expected to throw leaves
  the subject as it was; `call y.r(…)` on another instance does not change it.
  The Lean model follows the same rule.
- `msg { value: V }` funds the payer only when it holds less than `V`
  (the pranked sender, or the test contract when there is no prank).
- `msg::value` in a `test`, `fuzz` or `property` body reads the value of the
  last `msg { value: V }` step until the next call or `deploy` sends it. That
  call's arguments and the expectations on it read what it sent; later steps
  read 0. `V` is evaluated when the step runs, and the fields of one `msg` step
  read the context before it. An `assume` reads the value pending where it is
  written. Foundry and Lean follow the same rule.
- `sys { origin: O }` sets `tx.origin` for the following calls, together with
  the sender (the test contract when there is no `msg { sender }`), and for
  the factory deploys of `deploy` steps.
- `sys { block_number: N }` (also `blockNumber`, `number`) rolls the block;
  `sys { chainid: C }` (also `chainId`, `chain_id`) sets the chain id.
- A `msg` / `sys` field a step cannot set (anything but `msg { sender, value,
  timestamp }` and the `sys` fields above, `now` / `timestamp`, `balance` and
  `origin`) is **T43**.
- `expect throw platform::NonPayableValue` checks Solidity's own rejection of
  value sent to a non-payable entry point, which reverts with no data
  (`vm.expectRevert(bytes(""))`); Lean throws 90005. In a Lean `test` or
  `property`, a call that takes a `msg { value }` (or the first call under a
  `ctx { msg::value }` pin) into a route that is not `payable` is guarded on
  the value before the route runs, so the rejection precedes the route's own
  `where` checks, whatever the test expects. A literal zero needs no guard. The
  guard sits at the test's call, not in `<E>.Routes.<r>`: an internal `call`
  inherits the caller's message, and a hand-written theorem that applies
  `<E>.Routes.<r>` to a non-zero `ctx.value` has to state the rejection itself.
- `msg { value: V }` before a `deploy` step or the body's first
  `call constructor(…)` is that deploy's value, sent with `factory.deploy*`
  (a nonpayable `deploy*` under `evm.allow_constructor_payable: false`
  reverts on a non-zero value). On a route that is not `payable`, a zero
  value sends none and any other reverts the call.
- `call receive()` and `call fallback()` reach the special entry points with a
  low-level call: empty calldata for `receive`, one zero byte for `fallback`.
  Invariant actions on them do the same.

**Migration.** Earlier releases lowered test `sys::address` (and
`sys::balance`) to the test contract and funded `msg { value }` on the test
contract even under a prank. A test that used `sys::address` for "me" (token
holder, receiver, owner) now names the subject instead: write `msg::sender`.

Earlier releases also deployed the subject as the factory owner when
`msg { sender: X }` preceded the first `call constructor(…)` with `X` as its
first argument, and only then acted as `X`. That `X` now calls
`factory.deploy*` and is refused unless it is the factory owner. To deploy as
the owner and act as `X` afterwards, write `msg { sender: X }` after the first
`call constructor(…)`. The validator refuses the old form (**V81**).

### Structure

| Element | Description |
|---------|-------------|
| `test "name" for Entity` | Test declaration; `Entity` must be defined in scope |
| `skip from` | Optional modifier: skip all `from` clause sender verification in this test |
| `with { field: value }` | Optional initial state setup; fields must be valid members. A map pin `m: { k => v, .. }` (or `m: {}`) **replaces** the map, as on Lean: what the constructor wrote is gone, a repeated key keeps its last value, and the map's key list and `exists` flags follow the pin. A key may name a `let` of the body written before the first `call` (**Y02** otherwise). The same holds for invariant `init` pins and `deploy x = E(..) with { .. }`. Every pin overrides what the constructor wrote: an `init` pin that also supplies a constructor argument (`m_seed` for `in constructor(seed) => seed`) does so, and a member the constructor derives from that argument (`in constructor(seed) => seed + 1`) still starts at its own pin when it has one. On EVM the constructor runs first, so an unpinned member keeps the constructor's value; Lean starts from `State.default` with the pins and does not run the constructor (`W13`). |
| `let name = expr` | Untyped variable binding (numeric default for integer literals) |
| `let name: Type = expr` | Typed binding; initializer must be assignable to `Type` (**T30**) |
| `msg { field: value }` | Set message context fields (sender, value, etc.) |
| `sys { field: value }` | Set system context fields (now, balance, etc.) |
| `call route(args)` | Invoke a route; route must exist with matching arity |
| `deploy binding = Entity(...)` | Deploy a peer entity via the factory (imperative effect step; post-step `expect*` binds like `call`) |
| `expect state { ... }` | Assert state fields after the nearest preceding effect step |
| `expect throw N` | Assert the nearest preceding `call` or `deploy` throws user error code N (N **&lt; 90000**). Only other `expect`s of that call may stand between them (**T45**) |
| `expect throw platform::Name` | Assert the nearest preceding effect throws a **platform** code (see [Platform throw codes](#platform-throw-codes-90000)) |
| `expect throw Name(args)` | Assert the nearest preceding `call` reverts with the declared custom error `Name` and exactly these arguments (**T41**). Foundry checks the exact revert data; Lean compares the failure to `ThrowCode.custom "Name" args`. A form the target cannot check exactly is **T42** |
| `expect panic C` | Assert the nearest preceding `call` reverts with the Solidity `Panic(uint256)` code `C` (e.g. `0x11` overflow, `0x12` division by zero). Foundry and Lean (`ThrowCode.panic C`); on Lean only `lean.numerics: overflow-panic` raises arithmetic panics (**T42**) |
| `expect return E` | Assert the call returns expression E |
| `expect return == E` | Same equality assertion as `expect return E` |
| `expect <bool>` | Assert an arbitrary boolean after the call (see [Properties](#properties-and-their-test--fuzz-instances)) |
| `expect effects [...]` | Assert effects produced by the call |

**Nearest-effect binding:** for a sequence `effect_a; effect_b; expect …`,
assertions apply to **`effect_b`** only (the closest preceding `call` or
`deploy`). If `effect_a` throws, the test fails on that throw and the
`expect` is not evaluated.

On the **Lean** target, every `expect` that follows a `call` (or modeled
deploy step) is kept: each is bound as a `Prop` while that step’s
return/`w` is live, and the theorem goal is their conjunction
(`P₁ ∧ P₂ ∧ …`). The same applies to `property` bodies. Invariants already
conjoin every `check` the same way.

#### Platform throw codes (90000+)

Platform / harness codes use the range **90000–90999**. Authors must not
use numeric `throw N` or `expect throw N` with N ≥ 90000 (**V72**). Tests
may assert platform failures with **`expect throw platform::Name`** where
`Name` is listed below (unknown names → **V74**).

| Code | `platform::` name | Meaning |
| --- | --- | --- |
| 90001 | `FactoryUnauthorized` | `CambrianFactory.deploy*` caller not owner / not factory-deployed |
| 90002 | `Create2Occupied` | CREATE2 slot already taken |
| 90003 | `InsufficientBalance` | Transfer underfund (World / EVM) |
| 90004 | `AlreadyInitialized` | Second `initialize` on same contract |
| 90005 | `NonPayableValue` | Non-zero `msg::value` on non-payable route (EVM: Solidity's empty revert) |

EVM and Lean targets share this table by default; any intentional mismatch
is documented in [`docs/EVM_GAPS.md`](EVM_GAPS.md) § Platform throw parity.

**Deploy vs `msg` (factory mode):** a `deploy` step uses the harness
factory deployer; `msg { sender: … }` applies to subsequent **`call`**
steps, not to rewriting deploy auth. See factory deploy § above.

### Lenses (field path access)

State fields and return values support dot/index access for nested data:

```cambrian
// Record field inside HashMap
expect state { m_pools[0].reserve_a: 1500 }

// Nested HashMap
expect state { m_allowances[owner][spender]: 500 }

// Multiple fields in one expect
expect state {
    m_pools[0].reserve_a: 1000,
    m_pools[0].reserve_b: 500,
    m_count: 1
}

// Tuple index on state
expect state { m_pair.0: 10 }
```

### Return value assertions

```cambrian
// Scalar return
expect return 42

// Tuple return (full match)
expect return (0, 1000, 9999)

// Return lens — access individual element
expect return.0 == 0
expect return.field_name == 42

// Vec return — length and index
expect return.len == 3
expect return[0] == 42
expect return[0].name == 42

// Relational return checks are predicates, not the equality form above
expect return != 0
expect return > amount
expect return.field > 0
```

### Enum and Option assertions

```text
// Enum variant in state
expect state { m_state: State::Funded }

// Option values
with { m_resolution: none }
expect state { m_resolution: some("resolved") }
```

All these `expect` forms lower on EVM and on Lean, except the index into a tuple
member (`m_pair.0`): EVM has no tuple members (**E18**). A `with { ... }` block takes
plain values: a record literal does not parse there, and on EVM a pinned member
must be one storage word or a map, so the `Option` pin above is **X01** there
(Lean accepts it). Reach such a state with a `call` instead.

### Effect assertions

`expect effects [...]` lists effects of the preceding call; `..` matches any
run of effects.

**On Foundry (EVM)**, the list is exact: it equals the call's direct outgoing
calls in order and count, and `..` matches any run of them (including none).
Every send, capture (`var x = msg(args) ~> dest`) and `deploy` in the route is
one entry. A reverted call has no effects.

| Effect | Matches |
|--------|---------|
| `~> dest` | a call to `dest`; never a `deploy`, which calls the factory |
| `msg(args) ~> dest` | a call to `dest` whose calldata is `msg(args)` |
| `deploy Entity(args)` | the factory call deploying `Entity` with these arguments: identity values, then constructor arguments |

```cambrian
test "spawn deploys one child" for Parent {
    call spawn(1)
    expect effects [deploy Child(1, 7)]
}
```

`msg(args)` resolves against the destination's entity when the destination is
`Entity.address(…)`, else against the only route of that name and arity in the
program. Platform effects of other targets are refused (**E11**). **X02**
refuses an effect Foundry or the Lean call log cannot name: a typed send that names a private
route or does not resolve to exactly one route, `deploy` of an unknown entity or
with the wrong number of arguments, and `expect effects` after a `deploy x = …`
test step.

On **Lean**, the same list is checked against the ghost call log
(`WorldState.calls`). Every send, capture, raw transfer and `deploy` appends one
entry (`depth`, `source`, `target`, `value`, `kind`) before it runs; `kind` is
the program's `Cambrian.Generated.Call`: `raw`, `<Entity>_<route> args` for a
message (extern routes too), or `deploy_<Entity> args`. A message carries its
call depth (`MsgCtx.depth`, `0` at top level, the sender's plus one for a
message a route sends), so the direct calls of a spec's `call` are the entries
it appended at the spec's depth. The theorem states
`Cambrian.Effect.Matches [ … ] (WorldState.directCalls w calls_N ctx.depth)`,
with `Effect.to dest` for `~> dest` (`Effect.call dest Call.isDeploy`, which leaves
deploys out, when a route deploys), `Effect.msg dest (Call.<E>_<m> args)`,
`Effect.deploy (Call.deploy_<E> args)` and `Effect.anyRun` for `..`. X02 and
E11 apply to both targets.

### Testing routes with `from` clauses

Routes with `from` clauses verify the sender address. To test only the
business logic, add `skip from`:

> **Modifier order:** `test "..." for <Entity> skip from with { ... }` —
> the `skip from` modifier sits between the entity name and the
> optional `with { ... }` initial-state block. `skip from <Entity>` is
> not a valid form.

```cambrian
test "ping increments counter" for Vault skip from with { m_id: 42 } {
    call constructor()
    call acceptPing(0x000000000000000000000000000000000000aabb)
    expect state { m_ping_count: 1 }
}
```

The Lean target refuses `skip from` (**L7**): remove it, or set a sender that
satisfies the route's `from` clause.

### Multi-step tests

Tests can contain multiple `call` / `expect` sequences. State is threaded automatically — the output state of one call becomes the input for the next:

```cambrian
test "multi-step" for Counter with { m_count: 0 } {
    call increment()
    expect state { m_count: 1 }

    call increment()
    expect state { m_count: 2 }
}
```

State is also propagated after calls without explicit `expect` blocks.

### HashMap assertions

HashMap fields can be asserted with literal syntax:

```cambrian
test "balances" for Token with { m_balances: {} } {
    call transfer(alice, bob, 100)
    expect state { m_balances: { alice => 900, bob => 100 } }
}
```

A key in a map literal (in `with { ... }` or `expect state { ... }`) is an
identifier or an integer literal. Any other expression is a parse error at the
key; bind it to a `let` first and use the name.

Individual HashMap keys can be checked via lenses:

```cambrian
expect state { m_balances[alice]: 900 }
```

### Running tests

```bash
# EVM: transpile, then Foundry
cambrian-transpiler --project project.yaml
cd build && forge test

# Lean: Lake project (theorems; proofs are sorry by policy)
cambrian-transpiler --project project.lean.yaml --check-lean
```

## Properties (and their `test` / `fuzz` instances)

A **`property`** is Cambrian's abstract, parameterised statement about an
entity. It is the canonical construct for property-based testing and for the
Lean specification target. A property declares:

1. a **typed parameter list**, attached to the property *name* (before
   `for`), and
2. a **logical body** — context (`msg` / `sys`), `let` bindings, `assume`
   preconditions, `call`s, and `expect*` assertions.

Concrete *examples* (`test`) and randomised *sampling runs* (`fuzz`) are then
instantiated as **nested blocks** inside the property:

```cambrian
property "increment is monotonic" (amount: u64) for Counter with { m_count: 0 } {
    assume amount % 2 == 0          // logical precondition (flows to Lean)
    call increment(amount)
    expect state { m_count: amount }

    test "even-4" { amount: 4 }                  // concrete example
    fuzz "small"  { amount in 0..1000 }          // sampling instance
    #[runs(2000)] fuzz "wide" { amount in 0..=1000 } with { m_count: 5 }
}
```

A postcondition that is not equality is a boolean `expect`. The expression is
the ordinary Cambrian expression language (comparisons, `&&` / `||` / `!`,
arithmetic, field and index access, calls). It is legal in `property`, `test`,
and `fuzz` bodies.

```cambrian
property "transfer pays" (amount: U256, start: U256) for Token with { m_balance: start } {
    assume amount > 0
    call transfer(to, amount)
    expect return != 0
    expect return > amount
    expect m_balance >= start
    expect m_spent + m_balance == start
    expect return > 0 && m_balance >= amount
}
```

- `expect return E` and `expect return == E` stay equality assertions.
- `expect return != / < / <= / > / >=` and `expect return.field <op> …` are
  predicates. `expect return.field == …` stays an equality lens.
- A bare member name is the **post-state** field after that call. Bind the
  starting value (`with { m_balance: start }`, or a property parameter) to
  mention it. `with { m_balance: * }` still quantifies the initial value, but
  the name `m_balance` inside the predicate is the post-state field.
- When the assertion does not start with the `return` keyword, the preceding
  call's return value is the name `result`. That name is reserved in this
  `expect`: if a parameter, `let`, or member in scope is also called `result`
  and the predicate mentions it, validation reports **T38**. The implicit
  `result` exists only inside `expect <bool>`: mentioning it in a `let` or a
  `call` argument is also **T38**.
- `expect state { … }` stays a list of equalities. Invariant action bodies stay
  `bound` / `assume` / `skip if` / `advanceTime` only.

Notes:

- **Params attach to the property name, before `for`.** The entity never
  takes parentheses — `for Counter`, not `for Counter(amount: u64)`.
- The **body holds only logical steps** (`msg`/`sys`, `let`, `assume`,
  `call`, `expect*`). Sampling `bound`s are **not** allowed here — they live
  in the `fuzz` instances. This separation is what keeps the Lean theorem
  free of fuzzing artefacts (see below).
- Each **instance** binds the property's parameters:
  - `test [name] { p: value, ... } [with { init }]` — every parameter must be
    fixed to a concrete value.
  - `[#[runs(N)]] fuzz [name] { p in lo..hi, ... } [with { init }]` — each
    parameter is constrained to a sampling range; omitted parameters default
    to the full type range.
- The property-level `with { ... }` is the default initial state; each
  instance may override or extend it with its own `with { ... }`.
- Instance attributes: `#[runs(N)]` (fuzz only), `#[tag("INV-…")]`, and
  `#[skip_from]` (disable sender verification for that instance).
- A property with **no instances** still produces output: a single
  full-range `fuzz` harness when it has parameters, or a deterministic `test`
  when it has none. The Lean target always emits one theorem per property.

### Catalog links — `#[instantiates("STEM")]`

A project may keep its specification in catalog files (for example
`spec/*.properties.cam`) and declare supplemental `test` / `property` / `invariant` blocks that **link**
a catalog declaration instead of duplicating its body.

```cambrian
#[instantiates("PROP-RHT-001")]
test "integration pinned ctx" for RehearsalToken {
    msg { sender: HOLDER_A }   // pins only — catalog steps/expects unchanged
}

#[instantiates("PROP-RHT-003")]
property "CP-001 narrow bound" (amount: U256) for RehearsalToken {
    assume amount <= INITIAL_SUPPLY / 2   // delta only — merged onto catalog body
}

invariant "CP-001 stateful fixed total supply" #[instantiates("INV-RHT-001")] for RehearsalToken {
    init { m_total_supply: INITIAL_SUPPLY }   // delta only — actions/checks from catalog
}
```

| Surface | Attribute position | Merge mode |
| --- | --- | --- |
| `test` | before `test` | **overlay / pins only** — catalog steps and postconditions, from a property without parameters; supplemental sets harness pins (`init_state`, `ctx`, `name`, `tag`, …) only |
| `property` | before `property` | **extend** — supplemental body is delta (`assume` / extra steps) |
| `invariant` | before `invariant` **or** after invariant name, before `for` | **overlay** — catalog `action`/`check` base; supplemental `init` / overrides |

Rules (validation codes **T25**, **T26**, **T28**, **T29**, **T32**, **T33**, **T37**):

- `STEM` must resolve to exactly one catalog `property` or `invariant` for the same entity
  (**T25** empty, **T29** not found, **T26** ambiguous), of the matching kind (**T33**).
- Multi-entity invariants cannot be linked (**T32**).
- Linked `property` parameters must match the catalog signature (**T28**).
- Catalog roots consumed by links are marked **superseded** for EVM/Lean emit (no duplicate harness / theorem).
- Linked `test` must not replace catalog `call` / `expect` steps or postconditions — conflicting body or expects → **T37** (write a standalone `test` instead).
- **W12** (warning): linked `property` / same-name `invariant` overlay adds no delta (empty shell). Fan-out overlays (supplemental `invariant` with a **different** name than the catalog stem) are exempt.

**Test observability:** `expect emit EventName(args…)` in `test` blocks lowers to Foundry `vm.expectEmit` + `emit Entity.EventName(…)` before the next step. Event name/arity validated via **V34**/**V35**. Not allowed in `property` bodies (**T36**). The expectations written before a call belong to that call and match as Foundry's `expectEmit` does: each names an event the call emits (its own or a nested call's), and several in a row must appear in that order among the call's events, other events allowed in between. An event matches by its log: name, parameter types and which of them are `indexed`, whichever contract declares it (in Lean `Event.canon` maps such events to one). An event of an earlier call does not count, and a call that reverts has no events, so an `expect emit` before a call expecting a throw fails. The arguments are evaluated where the `expect emit` is written, before the call (Foundry evaluates the `emit` after `vm.expectEmit`), so a member or view read sees the pre-call state. An `expect emit` must be followed by a `call`, with no `deploy` in between (**T44**): with no call it has nothing to match, and Foundry checks a `deploy`'s events, not the later call's. In Lean each expected event is bound where it is written (`let __evK := …`); the statement records the event-log length before the call and requires `List.Sublist [__ev₁, …] (w.events.drop n)` after it; with an expected throw the obligation is `False`.

Catalog files must appear in `project.yaml` `sources:` (not `imports:`).

### Logical vs. technical: `assume` vs. `bound`

`assume` and `bound` look similar but play different roles:

| Construct | Role | Where it lives | Reaches Lean? |
|-----------|------|----------------|:-------------:|
| `assume <bool expr>` | **Logical** precondition | property body | **yes** (as a `→` hypothesis) |
| `bound x in lo..hi`  | **Technical** sampling range | `fuzz` instance | **no** |
| `bound x in lo..=hi` | inclusive sampling range | `fuzz` instance | **no** |

The Lean backend reads the `property` directly and emits

```text
theorem increment_is_monotonic :
  ∀ (amount : BitVec 64),
  … assume hypotheses … →
  … goal …
```

quantifying over the *full* parameter range with only the genuine `assume`
preconditions attached. Sampling `bound`s never appear, so a property's Lean
theorem is exactly as strong as its logic — no weaker because of a fuzzing
range you picked for speed.

### Forall-ized starting state (the `*` marker)

Pinning every "uninteresting" field to a default in `with { ... }` is
boilerplate-heavy, and for the Lean target you usually want the *opposite* of
a fixed start: a statement that holds for **any** initial value. The `*`
marker inside `with { ... }` opts a starting-state target into universal
quantification:

```cambrian
// "reset zeroes the counter from ANY starting value"
property "reset zeroes from any start" for Counter with { m_count: * } {
    call reset()
    expect state { m_count: 0 }
}

// `with { * }` forall-izes every state member at once
property "holds for any state" for Counter with { * } {
    call reset()
    expect state { m_count: 0 }
}
```

#### Entity state vs. blockchain context: `with { ... }` and `ctx { ... }`

Entity state and the blockchain/message context are **separate records**,
mirroring the runtime split (`State` vs. `MsgCtx` and the
World's `BlockEnv` on Lean). Entity-state fields live in `with { ... }`; blockchain/context
parameters (`msg::…`, `sys::…`) live in a dedicated `ctx { ... }` block. A
context marker inside `with { ... }` is rejected (`T22`).

```cambrian
// state pin in `with`, context forall in `ctx`
property "incr from any sender" (amount: u64) for Counter
    with { m_count: 0 }
    ctx { msg::sender: * } {
    call increment(amount)
    expect state { m_count: amount }

    fuzz { amount in 0..10 }
}

// context entries may also be pinned to a concrete value
property "incr from a fixed sender" (amount: u64) for Counter
    with { m_count: 0 }
    ctx { msg::sender: 0x1234, sys::now: 1000 } {
    call increment(amount)
    expect state { m_count: amount }

    fuzz { amount in 0..10 }
}
```

Forms accepted in `with { ... }` (entity state):

| Form | Meaning |
|------|---------|
| `field: v` | pin a state member to a concrete value |
| `field: *` | forall over a state member |
| `*` (bare) | forall over **all** state members (pins still win for listed fields) |

Forms accepted in `ctx { ... }` (blockchain/context):

| Form | Meaning |
|------|---------|
| `msg::x: v` / `sys::x: v` | pin a context parameter to a concrete value |
| `msg::x: *` / `sys::x: *` | forall over a context parameter |

Forall-izable context parameters: `msg::sender`, `msg::value`, `sys::now` /
`sys::timestamp`, `sys::chainid`, `sys::block_number`, `sys::balance`. On the
Lean target `msg::` fields seed the threaded `MsgCtx`, while `sys::` fields seed
the initial world (`sys::*` is read off the World): `sys::now` / `sys::timestamp` → `block.timestamp`, `sys::block_number`
→ `block.number`, `sys::chainid` → `block.chainId`, and `sys::balance` →
`w.balances` at the entity's own address (`E.address inst`). A `msg::value` pin is the value of
the body's first call or `deploy` in a property, and of every action on a route
that accepts value in an invariant (see
[A pinned `msg::value`](#a-pinned-msgvalue)). For invariants,
`sys::balance` seeding applies to **single-entity** invariants only —
multi-entity invariants have no single "self", so `sys::balance` is left
unseeded there.

Per-target semantics:

| Target | A forall-ized target becomes… |
|--------|-------------------------------|
| **Lean** | a `∀`-bound variable seeding the initial world / `ctx` |
| **fuzz** (Foundry) | a randomly **sampled** input (extra fuzz parameter + init pin / context step) |
| **test** (concrete) | a forall **state** field is dropped (keeps its default unless the instance pins it; warns `W8`); a forall **context** param is dropped silently; a concrete `ctx { ... }` pin still applies |

##### A pinned `msg::value`

Foundry and Lean give `ctx { msg::value: V }` the same meaning:

- In a **property** it is the value of the first call or `deploy` of the body,
  like a leading `msg { value: V }` step; later calls send none. The harness's
  own deployment of the subject takes no value. `msg::value` reads `V` in
  `assume`s, and in the body up to the first call and the expectations on it,
  then 0. A first call to a route that is not `payable` is rejected
  (`platform::NonPayableValue`).
- In an **invariant** every action on a route that accepts value sends `V`
  (funded as `msg { value }` is), and an action on any other route sends none,
  so the pin does not turn it into a call that always reverts. `msg::value`
  reads `V` in the body of an action that sends it and 0 in any other, and `V`
  in `check` and `track`. `setUp`'s deployments take no value.
- `msg::value: *` in an invariant is one value for the whole trace. Lean
  quantifies over every `U256`; Foundry picks one random value per campaign,
  below 2^128, so that repeated sends cannot overflow a balance.

Lean does not credit the callee's `sys::balance` with a value a test or trace sends
([`EVM_GAPS.md`](EVM_GAPS.md)).

For example, `with { m_count: * }` emits the Lean theorem

```text
theorem reset_zeroes_from_any_start :
  ∀ (m_count : BitVec 64),
  let w := … { Counter.State.default with m_count := m_count } …
  … = 0
```

while the fuzz harness samples `m_count` as an input and seeds the initial
state with it. A concrete `test` instance cannot quantify, so a forall field
left unpinned there falls back to its default (and the validator emits `W8`).

### Desugaring for the EVM backend

For every non-Lean target the transpiler **desugars** each property into the
existing `test` / `fuzz` shapes the Foundry backend already understands:

- a `fuzz` instance becomes a fuzz harness whose body prepends a
  `bound p in lo..hi` step for each ranged binding, then the property's
  logical body (so `assume` / `call` / `expect*` carry over);
- a `test` instance becomes a concrete test whose body prepends a
  `let p = value` for each binding, with `assume` preconditions dropped (the
  chosen values are presumed to satisfy them).

`bound` and `assume` therefore still lower to Foundry preconditions:

- **Foundry**: `assume` → `vm.assume(...)`, `bound` → `StdUtils.bound(...)`.

### Cross-target support

Fuzz tests are emitted on a best-effort basis to every backend the project
has enabled. The validator emits `W7` warnings for parameter types that a
particular backend cannot fuzz natively (rather than failing the build).

Currently supported parameter types on Foundry:

| Type           | Foundry |
|----------------|:-------:|
| `u8…u128`      | yes     |
| `i8…i128`      | yes     |
| `U256`         | yes     |
| `bool`         | yes     |
| `address`      | yes     |
| `bytes`, `bytes4`, `bytes32` | yes     |
| `i256`, `pubkey`, `Address<E>`, `String`, collections, records | fallback (`W7`) |

### Project-wide configuration

**EVM constructor policy** (`evm:` block, optional):

```yaml
evm:
  allow_constructor_payable: false   # reject deploy value; CREATE2 passes no value
```

Absent or `true`, a deploy may carry value. See
[§ `payable` auto-detection (EVM)](#payable-auto-detection-evm).

Global fuzz parameters live under a top-level `fuzz:` block in
`project.yaml`:

```yaml
fuzz:
  runs: 256                # iterations per fuzz test (default 256)
  seed: 0                  # 0 = nondeterministic; non-zero pins the RNG
  shrink: true             # enable shrinking on failure (default true)
  max_local_rejects: 1024  # how many `assume` rejections per case
```

The values are written into Foundry's `[profile.default.fuzz]` (`runs`,
`seed`, `max_test_rejects`) inside the generated `foundry.toml`.

### Validation rules specific to properties

| Code | Binding | Meaning |
|------|---------|---------|
| `T10` | Universal | Property parameter names must not collide with entity members; a `let` must not shadow a parameter. |
| `T11` | Universal | `bound` is not allowed in a property body (move it into a `fuzz` instance); an instance binding must reference a declared property parameter (and only once). |
| `T12` | Universal | `assume` body must be a boolean expression. |
| `T13` | — (folded into `W7`) | *Not emitted as a separate code* — unsupported parameter types produce a `W7` fallback-strategy warning. |
| `T17` | Universal | An instance binding uses the wrong form for its kind — `test` requires `p: value`, `fuzz` requires `p in lo..hi`. |
| `T18` | Universal | A `test` instance must bind every property parameter to a concrete value. |
| `T19` | Universal | A forall marker `field: *` references a field that is not an entity member (applies to properties and invariants). |
| `T20` | Universal | A context marker `msg::x` / `sys::x` in a `ctx { ... }` block uses an unknown parameter (allowed: `msg::{sender,value}`, `sys::{now,timestamp,chainid,chain_id,block_number,blockNumber,balance,origin}`). |
| `T21` | Universal | A field is both pinned (`field: v`) and forall-ized (`field: *`) in the same `with { ... }`. |
| `T22` | Universal | A context parameter (`msg::x` / `sys::x`) was declared in `with { ... }` / `init { ... }`; context belongs in a dedicated `ctx { ... }` block (entity state and context are separate records). |
| `T23` | Universal | A context parameter is declared more than once in the same `ctx { ... }` block. |
| `T24` | Universal | `deploy <b> = <Entity>(...)` names an entity the program does not declare. |
| `T25` | Universal | A `deploy` binding name is already bound to another deployed contract in the same body. |
| `T26` | Universal | `deploy <b> = <Entity>(...)` passes the wrong number of constructor arguments (identity members arrive through `with { ... }`, not as parameters). |
| `T27` | Universal | A field seeded in `deploy ... with { ... }` is not a member of the deployed entity. |
| `T28` | Universal | `call <b>.<route>(...)` targets a name that no earlier `deploy` bound — the generated harness declares each peer as a local, so a forward reference would not compile. |
| `T29` | Universal | `call <b>.<route>(...)` names a route the **peer** does not declare, or passes the wrong arity (the route is resolved on the peer, not on the entity under test). |
| `T30` | Universal | Typed spec `let name: Type = expr`: duplicate name, parameter shadow, or initializer not assignable to `Type`. |
| `T31` | Universal | A `fuzz` / invariant `bound` range with literal endpoints is empty. |
| `T38` | Universal | Boolean `expect <expr>` is not boolean-shaped, mentions `result` on a route with no return type, or mentions `result` when that name is already a parameter, `let`, or member; the implicit `result` is also rejected in any step other than `expect <bool>`. |
| `T39` | Language Solidity | `expect state` reads a member with no public Solidity getter (`Vec` members, records holding a `Vec` / `HashMap`, a payload enum with a `Vec` payload, or a map whose value is one of those; `String` / `bytes` members are public and readable), or compares a whole record or tuple member, whose getter returns its fields one by one. Assert a field path (`m.f: v`), or through a `view` route and `expect return` instead. |
| `T40` | — | **Retired**. A specification position the Foundry harness cannot print, `assume` included (e.g. `cam_encode<T>(x)`), is X01. |
| `T41` | Universal | `expect throw Name(args)` names no error declared in the called entity or at program scope, or passes the wrong number of arguments; or a call carries more than one revert assertion (`expect throw …` / `expect panic …`). |
| `T42` | Targeted | `expect throw Name(args)` or `expect panic C` that the target cannot check exactly: any use off Foundry (EVM) and Lean; one that does not follow a `call` or `deploy` step; on Foundry, an error with a parameter that is not a scalar, address or payload-free enum; on Lean, one after a `deploy` step (Lean installs the peer's state without running its constructor) or an error parameter Lean cannot compare (`HashMap`, tuple, recursive type). Init / constructor calls are checked on both (the factory bubbles the revert data). |
| `T43` | EVM domain | A `msg { .. }` / `sys { .. }` step in a `test` / `fuzz` / `property` names a field the harness cannot set (see Test call context). It used to become a comment, so the test ran without the pin. |
| `T44` | Universal | An `expect emit` in a `test` / `fuzz` body is not followed by a `call`, or a `deploy` comes between it and that call. Foundry fails the first and checks the `deploy`'s events in the second; Lean had no call to attach the first to (its statement lost the expectation) and attached the second to the later call. |
| `T45` | Universal | Another step (`let`, `msg { .. }`, `sys { .. }`, …) stands between a `call` or `deploy` and its `expect throw` / `expect panic`. Foundry had already let the call revert, and Lean ended the statement there and lost the rest of the body. |
| `W7`  | Targeted | Parameter type degrades to a default strategy on a particular backend. |
| `W8`  | Universal | A `test` instance leaves a property-level forall **state** field unpinned, so it falls back to the field's default (the concrete test cannot quantify). |

## Stateful invariant tests

Stateful invariants extend fuzz testing to **random call sequences**: instead
of one parameterised step the harness picks an action from a user-defined
pool, applies it to the entity, and re-evaluates a set of boolean predicates
after every successful call. They are intended to catch state-machine bugs
that single-call fuzz tests cannot reach.

```cambrian
invariant "count never exceeds bound" for Counter {
    init { m_count: 0 }

    // optional: rotated through `_ctx.sender`
    senders { 0x00000000000000000000000000000000000000aa, 0x00000000000000000000000000000000000000bb }

    action increment(amount: u64) {
        bound amount in 0..1000    // per-action precondition
    }
    action reset() { }

    check m_count <= 1_000_000_000
}

invariant "reset must succeed" for Counter
    #[fail_on_revert]              // any revert fails the trace
{
    action increment(amount: u64) { bound amount in 0..100 }
    action reset() { }

    check m_count >= 0
}
```

| Construct | Meaning |
|-----------|---------|
| `invariant "name" for Entity { ... }` | Top-level declaration, single-entity. |
| `init { m_field: ... }` | Optional initial **state** (same shape as `with { ... }` on tests). An **empty** `init { }` is legal and, on a supplemental `#[instantiates("STEM")]` overlay, **clears** catalog init pins (genesis-only overlays). Supports the `*` forall marker (`m_field: *` / bare `*`) — `∀`-quantified on the Lean target; on the dynamic (Foundry) target each forall **state** field is seeded with a fuzzer-random value (a `vm.random*` cheatcode). The sample is shaped to the member's type so the seeded storage slot is canonical — `address` masks to 160 bits and `bool` collapses to `0/1`, while wider/integer types take a full 32-byte word (masked to the declared width on read). Context params (`msg::*`/`sys::*`) are **not** allowed here — use `ctx { ... }` (`T22`). When the constructor runs before the trace (some member it initializes is left unpinned), it runs on fresh state and the pins are then written over what it stored, on both targets (Foundry `vm.store`s them after `initialize`); a pin that supplies a constructor argument also feeds that argument. |
| `with { m_field: ... }` | Alias for `init { ... }`. **Identity members may also be assigned here** — the harness threads them straight into the entity's constructor before the trace starts, so `Entity.address(...)` calls in `check` predicates resolve to the deployed instance. Constants / pure expressions only. |
| `ctx { msg::x: …, sys::y: … }` | Optional blockchain/context record for the trace (separate from entity state). Concrete pins set the initial sender / timestamp / value (Foundry: `targetSender` / `vm.warp`; a `msg::value` pin is sent by the actions on payable routes only). Without `senders { … }`, the handler sends every action from the pinned `msg::sender` (`vm.prank`); beside `deploy { … }` that address stays out of the `targetSender` pool. The `*` forall marker randomizes: `sys::now: *` seeds a random initial timestamp; `msg::sender: *` leaves Foundry's sender pool unrestricted (per-call fuzzing). On the Lean target both namespaces are modelled: `msg::` fields seed the threaded `MsgCtx`, `sys::{now,timestamp,block_number,chainid}` seed the initial world's `BlockEnv` (forall `sys::*` becomes a `∀`-bound `U256`), and `sys::balance` seeds `w.balances` at the entity's own address (single-entity invariants only — multi-entity has no single "self"). |
| `deploy { addr }` | Optional **setup** deployer: the init/constructor route runs once before the trace with `msg.sender = addr`. Exactly one address (V58). Not supported on multi-entity (`for { … }`) invariants (V59). When omitted, the constructor runs as the factory (Lean: `<Entity>.deployer`) and unmatched address ctor slots get the harness: `address(_handler)` on EVM (handler-first factory deploy), a fixed address outside the scenario's literals on Lean. Neither is a sender, so the trace never holds what the constructor gives its caller (W13). |
| `senders { addr1, addr2 }` | Optional **trace** pool: Foundry rotates who calls the **handler** (`targetSender`), not the SUT directly. The handler forwards `msg.sender` into entity calls via `vm.prank` when `senders { … }` is declared or `ctx` pins `msg::sender`. Deploy address is **not** in this pool unless also listed (W14 if duplicated). |
| `action route(<params>) { bound|assume }` | Routes the harness may pick. Per-action body may only contain `bound`/`assume` preconditions. |
| `check <bool expr>` | One or more invariants, all conjoined and re-checked after every successful call. The expression uses the same **ComputeExpr** surface as route bodies, `pure fn`, and Lean spec checks (arithmetic, comparisons, `HashMap` iteration, library calls). On EVM, a check that reads a whole member map (e.g. `m.keys().fold(...)`), a whole record member, or an element of a `Vec` member (`v[i]`; the array is internal) runs inside its entity, in a test-only `<E>_CamHarness` subclass the Foundry `setUp` swaps in; one the harness cannot run fails as **I17** *(Language Solidity)* rather than silently passing. Read-only entity routes called from `check` (e.g. `totalSupply()`) get an inferred Solidity `view` modifier when the route has no member transforms and no mutating actions, even if the source omits the `view` keyword. |
| `#[fail_on_revert]` | Optional attribute: when present, any revert during the trace fails the test (default: skip reverting steps and continue). On Lean, `runTrace` matches this schedule: without the attribute (or with `fail_on_revert: false` in project config), an `.error` step does **not** abort the rest of the trace. |

### Explicit invariant construction (bounded EVM/Lean surface)

`construct(0x11, 0x22, 7)` supplies the complete constructor argument list in
declaration order. Unlike `init`, it does not guess inputs from desired storage.
The constructor executes before the trace; failed setup is failure even when
action reverts are tolerated. Lean uses `RouteResult.okAnd` for this setup.

The current surface requires one single-entity, non-identity invariant, one
explicit `deploy { address-literal }`, and closed bool/address/unsigned-integer
literals matching parameter types and widths. Duplicate clauses, missing or
extra arguments, `init`/forall-state pins and `ctx.msg::sender` conflict are I19
errors. Catalog instantiation
preserves construction unless explicitly rebound and conjoins added checks with
catalog predicates; it cannot replace them with a weaker predicate.

**Factory context limitation:** in the deterministic Foundry harness the factory
calls `initialize`; a legacy `deploy` literal does not make that literal the real
factory address. Until context parity is modeled, `construct` rejects setup with
context reads, helper calls, `from` clauses or route-body actions. It supports
parameter/state-only initialization, not general factory-context equivalence.

### Predicate lowering (EVM)

Invariant `check` clauses are **predicates**: the boolean expression is the
same **ComputeExpr** grammar as route bodies and `pure fn` (arithmetic,
comparisons, `HashMap` folds, `library` calls like
`TokenSpec::sum_balances(m)`). On EVM:

1. A check prints in the Foundry invariant test contract from its typed form,
   reading members through their getters (`_<entity>.<member>()`) and calling
   routes on the deployed instance.
2. A check that reads storage no getter returns — a whole member map, as in
   `m.keys().fold(...)` or `TokenSpec::sum_balances(m)` — runs inside its
   entity: the test file declares `<E>_CamHarness is <E>` with one
   `_cam_inv_<slug>_<n>() public view` function per such check, and `setUp`
   swaps that code in at the deployed address (`vm.etch`, built inside a state
   snapshot with the instance's own factory and identity immutables). The
   production contract carries no test code. Such a check reads one contract;
   a map it iterates keeps its `_keys` array in the entity.
3. Read-only routes referenced from `check` (e.g. `totalSupply()`) get an
   inferred Solidity `view` modifier when the route has no member transforms
   and no mutating actions, even without the `view` keyword in source.
4. A check neither form can print fails validation as **I17** *(Language
   Solidity)* — the Foundry harness, not Lean — with both reasons, instead
   of a silent `require(true)`: for example one that iterates a map of two
   contracts, or one that iterates a member map and reads `trace::*` (handler
   counters live in the test contract).

Lean lowers the same ComputeExpr via `gen_expr` in `<E>Spec.lean`.

### Action preconditions: `assume` vs. `skip if`

A per-action body may gate the action on the current entity state, the
current world/context, **and** the trace so far. Two keywords with
distinct semantics are available:

| Keyword | Meaning | Effect when the condition is false |
|---------|---------|-----------------------------------|
| `assume <bool expr>` | **Exclude** the action from the trace space. The action only runs when `<expr>` holds. | The step is rejected: dynamic backends discard the case (`vm.assume` / `prop_assume!`); the Lean theorem only quantifies over *well-formed* traces (a `traceValid … = true →` hypothesis). |
| `skip if <bool expr>` | **No-op** the action. The action is still "taken", but does nothing when `<expr>` holds. | The harness advances to the next step without calling the route (the step counts in `trace::length` only, and leaves state unchanged except for an `advanceTime` above it). |
| `bound v in lo..hi` | Constrain a fuzz **parameter** to a numeric range. | The case is rejected (same as `assume`), keeping the parameter inside `[lo, hi)` (or `[lo, hi]` with `..=`). |

A body runs once, from the top, on every target, and the action ends
**rejected** (an `assume` fails or a `bound` is out of range), **skipped** (a
`skip if` holds), **reverted** (its call reverts) or **run**. Each condition sees
the time moved by the `advanceTime`s above it, and nothing below a `skip if` that
holds is evaluated. When a call reverts and the trace goes on
(`fail_on_revert: false`), the time its body moved stays moved.

On the Lean target (default profile) the generated spec emits a `stepValid`
predicate (one arm per action: the body rejects nothing) and a `traceValid`
fold; the theorem gains a `traceValid w inst ctx accInit trace = true →`
hypothesis. `stepValid` carries the `assume`s and the `bound`s that read the
state; a `bound` between constants is a sampling hint that Lean leaves out, so
the theorem covers the parameter's whole range. An invariant with neither emits
no `stepValid`/`traceValid`.

### Trace-aware accessors (`trace::*`)

Inside an invariant's `assume` and `check` expressions you may reference
the trace executed so far via three built-in accessors:

| Accessor | Type | Meaning |
|----------|------|---------|
| `trace::length` | `Nat` / `uint256` | Number of steps taken strictly before the current evaluation point, skipped and reverted ones included. In an `assume` this is the index of the action about to run; in a `check` it is the full trace length. |
| `trace::count(route)` | `Nat` / `uint256` | How many calls of `route` have succeeded so far. `route` must be a bare name of a declared `action` in this invariant. |
| `trace::lastWas(route)` | `Bool` | `true` iff the last call that succeeded was of `route` (`false` before the first one). A skipped or reverted step does not change it. |

```cambrian
invariant "deposits lead withdrawals" for Vault {
    init { m_balance: 0 }

    action deposit(amount: u64) {
        bound amount in 1..100
        assume trace::length < 10                       // cap the trace
    }
    action withdraw(amount: u64) {
        bound amount in 1..100
        assume m_balance >= amount                      // state condition
        assume !trace::lastWas(withdraw)                // no two in a row
        assume trace::count(withdraw) <= trace::count(deposit)
    }

    check m_balance >= 0
    check trace::count(deposit) >= trace::count(withdraw)
}
```

The accessors are sugar over a per-trace accumulator that is **only
emitted when actually referenced**:

- **Lean**: a minimal `TraceAcc` structure (only the referenced
  `len` / `count_<route>` / `last` fields), `accInit` / `accUpdate`, and
  (when a `check` reads `trace::*`) a `finalAcc` fold. When an action can be
  skipped or can revert, `accUpdate` takes whether the call succeeded and
  `finalAcc` follows the worlds of the trace. The route transition (`step` /
  `runTrace`) is never touched.
- **Foundry**: handler storage counters (`_traceLen`,
  `_traceCount_<route>`, `_traceLast_<route>`) bumped after each
  successful action call; `_traceLen` also when the step is skipped or its call
  reverts.

`trace::*` accessors are restricted to `assume` and `check` (see `I15` /
`I16`); they are rejected in `bound` endpoints, `skip if`, `derived`
bodies, `track` bindings, and outside invariants, so the route
transition stays pristine.

### Cross-target support

Invariants are emitted to Foundry on `--target evm` and to Lean theorems
on `--target lean`:

- **Foundry** (deterministic / `CREATE2` projects): handler-first harness —
  `setUp()` deploys `CambrianFactory`, constructs an empty `Handler`, calls
  `factory.deploy*(address(_handler), …)` for each SUT instance, seeds
  leftover / forall state, then `handler.cam_wire(…)` before
  `targetContract(address(_handler))`. No `new Entity(…)` / `.initialize(…)`
  on the SUT in invariant tests. A per-invariant `Handler` wraps each
  `action` and applies `bound`/`assume`; `Invariant_<name>Test` registers it
  via `targetContract` / `targetSelector` / `targetSender`. Each `check`
  becomes `function invariant_<name>()` using `require` (trace counters read
  `_handler._traceLen()` / `_handler._traceCount_<route>()`).
- **Lean**: `Action` + `step` + `runTrace` in `<E>Spec.lean`.

### Project-wide configuration

```yaml
invariant:
  runs: 256                 # number of randomised traces (default 256)
  depth: 50                 # maximum sequence length per trace (default 50)
  fail_on_revert: false     # global default; per-invariant attribute wins
  seed: 0                   # 0 = nondeterministic; non-zero pins the RNG
  max_local_rejects: 1024   # max `assume` rejections per trace
```

These values are wired into Foundry's `[profile.default.invariant]`
section in the generated `foundry.toml`. Lean reads the same `invariant`
declaration for theorem statements (runs/depth do not apply).

### Multi-entity (system) invariants

A single invariant can drive a *system* of named instances spanning multiple
contracts, by listing the instance map in the header:

```cambrian
invariant "vault sum equals treasury total" for { v: Vault, a: Vault, t: Treasury }
    #[fail_on_revert]              // optional
{
    init v { m_balance: 0 }
    init a { m_balance: 0 }
    init t { m_total: 0 }

    // optional, global, rotated round-robin
    senders { 0x00000000000000000000000000000000000000aa, 0x00000000000000000000000000000000000000bb }

    action v.deposit(amount: u64) { bound amount in 0..1000 }
    action a.deposit(amount: u64) { bound amount in 0..1000 }
    action t.credit(amount: u64) { bound amount in 0..1000 }

    check v.m_balance + a.m_balance >= t.m_total
}
```

| Construct | Meaning |
|-----------|---------|
| `for { name: Entity, ... }` | Multi-entity header. Two or more instances of the same entity are allowed (e.g. `v: Vault, a: Vault`). |
| `init <inst> { field: value, ... }` | Per-instance initial state. Replaces the flat `init { ... }` block of the single-entity form. |
| `action <inst>.<route>(<params>) { ... }` | Action targeted at a specific instance. The `<inst>.` qualifier is required in the system form. |
| `check <inst>.<member> ...` | Member references in the predicate must be qualified with `<inst>.` to disambiguate between instances. |

The single-entity form (`for <Entity>`) keeps working unchanged; internally it
desugars to a one-instance system with `name = "_self"` so that the rest of the
codegen pipeline is uniform.

### Cross-target support for multi-entity invariants

| Backend       | Supported | Notes |
|---------------|-----------|-------|
| Foundry       | Yes       | Single `Handler_<name>` with empty ctor + `cam_wire(…)`; `setUp()` factory-deploys instances in topo order (forward siblings use `predict*` asserts). Wrappers named `<inst>_<route>`. Checks lower `<inst>.<member>` to `_<inst>.<member>()`. ≥2 instances of the same entity require distinct `identity` members (**I18**). |
| Lean          | Yes       | One `step` over all instances. Action bodies lower as in single-entity invariants: `skip if` is the step's run condition, `advanceTime` moves the block, and `assume` and state-dependent `bound`s (reading the target's or any instance's members) restrict the statement to traces where `traceValid` holds. `trace::*` is refused (**X01**). |

### Foundry handler additions

The Foundry backend supports a richer handler vocabulary.

```cambrian
invariant "borrowed never exceeds total assets" for LendingPair
    #[tag("INV-LEND-001")]    // audit-trail marker; surfaces in fn name
    #[runs(2000)]             // per-decl forge-config invariant.runs
    #[depth(80)]              // per-decl forge-config invariant.depth
    #[with_time]              // expose synthetic advanceTime(secs)
{
    init { m_total_assets: 1000, m_borrowed: 0 }

    track {
        let initial_total = m_total_assets    // captured once in handler
        let initial_borrowed = m_borrowed      // ctor; visible by name
    }                                          // in check / action / derived

    derived utilization() -> u128 {
        return (m_borrowed * 100) / m_total_assets
    }

    exclude senders { 0x0000000000000000000000000000000000000001 }
    exclude selectors { accrueInterest }       // excludeSelector(...)

    action deposit(amount: u128) {
        bound amount in 1..m_total_assets      // computed bound (T11 relaxed)
    }

    action withdraw(amount: u128) {
        skip if m_total_assets == 0            // if (cond) return; -- no
                                                // rejection counter bump
        bound amount in 1..m_total_assets
    }

    action accrueInterest() {
        advanceTime(3600)                      // vm.warp + vm.roll
    }

    check m_borrowed <= m_total_assets
    check utilization() <= 100                 // calls handler-side derived
    check m_total_assets >= initial_total      // refers to track binding
}
```

| Construct | Lowering on Foundry |
|-----------|----------------------|
| `#[tag("INV-XXX")]` | NatSpec `/// @dev tag: INV-XXX`, function-name suffix `_INV_XXX`, revert-message prefix `[INV-XXX] ...`. |
| `#[runs(N)]` / `#[depth(N)]` | `/// forge-config: default.invariant.runs/depth = N` annotation directly above the generated `invariant_*` function. |
| `#[with_time]` | Synthetic `advanceTime(uint256 secs)` action exposed on the handler + added to `targetSelector`. |
| `track { let name = expr; ... }` | One `<T> public name;` field per binding on the handler; constructor captures the value once. Bare `name` references lower to `_handler.name()` in checks. |
| `derived name(p: T) -> T { ... return e; }` | `function name(...) public view returns (T) { ... return e; }` on the handler; bare `name(args)` lowers to `_handler.name(args)`. Validator I12: body may only contain `let` bindings. |
| `skip if cond` | `if (cond) return;` inside the action wrapper (after `_traceLen++` when the invariant reads `trace::length`) — early-exit without bumping the rejection counter, unlike `assume`. |
| `advanceTime(secs)` | `vm.warp(vm.getBlockTimestamp() + secs); vm.roll(vm.getBlockNumber() + 1);` Lives inside an action body; the body runs in source order, so one written before a `skip if` happens even when the action is skipped, and with several `skip if`s each one keeps the time moved before it. The clock is read through the cheatcodes, as is every `sys::now` / `sys::timestamp` / `sys::block_number` (and `msg::timestamp`) read in test and handler code: under via-IR with the optimizer, the generated default, a second `block.number` in one function may reuse the first. Lean moves the World's block the same way (timestamp + `secs`, number + 1), in the same order around `skip if`, also for the `#[with_time]` action. |
| `exclude senders { addr1, addr2 }` | One `excludeSender(...)` per address in `setUp`. |
| `exclude selectors { route1, route2 }` | A FuzzSelector entry passed to `excludeSelector(...)` containing the named action wrappers. Validator I14: every name must match a declared action (or `advanceTime` when `#[with_time]` is on). |
| `bound x in lo..hi` (computed) | `lo` / `hi` may now reference entity members and snapshot bindings; threaded through `substitute_member_accessors`. T11 still requires `x` to be an action parameter. |

### Tiered Foundry profiles

Project mode always writes a `foundry.toml`, for projects without tests too.
Single-file mode writes one only when the file has a `test`, `fuzz`,
`invariant` or `property` block.
Every profile compiles with **via-IR and the optimizer** unless the project sets
`foundry: { via_ir: false }` / `optimizer: false`: generated routes can keep more
values live than the legacy pipeline's 16 reachable stack slots ("stack too deep"),
and only via-IR with the optimizer moves the excess to memory. Generated tests do
not depend on it: each `call` step (its arguments, the call, and the expectations
that read its result) is its own Solidity block, so a long test keeps only its
`let`s and deploy handles live across steps. The generated inline
assembly is marked `memory-safe` for that (the upgrade proxy's `fallback`, in its own
contract, is the exception). Single-file mode, which has no project YAML, uses these
defaults too.
`generate_foundry_toml` always emits three extra profiles alongside
`[profile.default]`: `deploy`, the deployment build (optimizer on,
`foundry.optimizer_runs` / `via_ir` / solc / EVM version and remappings as
configured; `FOUNDRY_PROFILE=deploy forge build --sizes`), and the two test
tiers:

```toml
[profile.cambrian]                # cheap CI cycle
[profile.cambrian.fuzz]
runs = 100
[profile.cambrian.invariant]
runs = 50
depth = 50

[profile.cambrian_night]          # overnight stress
[profile.cambrian_night.fuzz]
runs = 10000
[profile.cambrian_night.invariant]
runs = 5000
depth = 250
```

Override per-profile knobs in `project.yaml`:

```yaml
foundry:
  profiles:
    cambrian:
      fuzz_runs: 200
      invariant_runs: 100
    cambrian_night:
      invariant_runs: 20000
      fail_on_revert: true
```

Run the suite via `FOUNDRY_PROFILE=cambrian forge test` (CI) or
`FOUNDRY_PROFILE=cambrian_night forge test` (nightly).

### Deploy script vs Foundry test harness (EVM)

On `--target evm`, Cambrian lowers `test` / `property` / `fuzz` / `invariant` blocks
from `project.yaml` `sources` into **`test/*.t.sol`** contracts executed by **`forge test`**.
That harness is the semantic gate for properties, factory deploy wiring
(`CambrianFactory.deploy*` in `setUp` / handler-first invariants) and platform
throws such as `expect throw platform::FactoryUnauthorized`
(`throw(90001)` on unauthorized factory `deploy*`).

A **Foundry deploy script** (`script/*.s.sol`, `forge script … --broadcast`) is an
operator path for a chain deployment (factory deploy, CREATE2 instance, env-guarded
chain id). The transpiler does not generate one, and a deploy script does not
substitute for the generated test suite: property / invariant coverage remains in
`.cam` sources and must stay green under `forge test`.

### Validation rules specific to invariants

| Code  | Binding | Meaning |
|-------|---------|---------|
| `I1`  | Universal | Each `action <name>` must reference an existing route on the entity. |
| `I2`  | Universal | Action parameter list must match the route signature in arity and types. |
| `I3`  | Universal | Each `check` expression must look like a boolean. |
| `I4`  | Universal | Action body may only contain `bound`/`assume`/`skip if`/`advanceTime(...)`. |
| `I5`  | Universal | Invariant must declare at least one `action` and at least one `check`. |
| `I6`  | Universal | `deploy { ... }` and `senders { ... }` entries must be address/pubkey literals or constant identifiers. |
| `V58` | Universal | `deploy { ... }` must contain exactly one address. |
| `V59` | Universal | `deploy { ... }` is forbidden on multi-entity (`for { … }`) invariants. |
| `W13` | Universal | Constructor bootstrap without explicit `deploy { ... }`: the constructor runs as the factory, unmatched address arguments get the harness address (informational). |
| `W14` | Universal | Deploy address is also listed under `senders` (informational). |
| `W15` | Universal | Invariant `check` uses `==` against a constant on a member or simple view while a non-excluded `action` can decrease that scalar (ill-posed / vacuous under fuzz). |
| `I8`  | Universal | Instance names must be unique within an invariant. |
| `I9`  | Universal | Each instance's entity must exist; every `action <inst>.<route>` must reference a declared instance. |
| `I10` | Universal | Per-instance `init <inst> { field: ... }` keys must be members of the corresponding entity. |
| `I11` | Universal | In a multi-entity invariant, `check`/`bound`/`assume` member references must be qualified with `<inst>.<member>` (bare names are ambiguous). |
| `I12` | Universal | `derived <name>(...) -> T { ... }` body may only contain `let` bindings; queries are pure view helpers. |
| `I13` | Universal | Names declared inside `track { let name = expr; ... }` must be unique. |
| `I14` | Universal | Every name listed in `exclude selectors { ... }` must match a declared `action` (or `advanceTime` when `#[with_time]` is on). |
| `I15` | Universal | `trace::count(route)` / `trace::lastWas(route)` must name a declared `action` route in the invariant; the accessor name must be `length`, `count`, or `lastWas`. |
| `I16` | Universal | `trace::*` accessors are only allowed inside an invariant's `assume`/`check`; rejected in `bound`/`skip if`/`derived`/`track`, routes, properties, and tests. |
| `I17` | Language Solidity | Invariant `check` the Foundry harness cannot run: the test contract cannot print it and it cannot run inside its entity's test-only harness (e.g. it iterates a member map and reads another contract or `trace::*`), or that calls a route whose Solidity function is neither `view` nor `pure` (a route with member transforms or state-changing actions; the check is a `view` function). Rewrite as a `view` route if needed. Lean does not fire this rule. |
| `I18` | Domain EVM | Multi-instance invariant: ≥2 instances of the same entity without `identity` members, duplicate resolved identity tuple across instances, or cyclic instance deploy-order graph. |
| `I19` | Universal | Invariant `construct(...)` misuse: not a single-entity, non-identity invariant with one explicit `deploy { address }`; duplicate clause; missing / extra / non-literal / mistyped arguments; combined with `init` / forall-state pins or a conflicting `ctx { msg::sender }`. |

### Coverage-guided fuzzing

Foundry's own random-fuzz `forge invariant` runner is enabled by default for

the EVM target and does not require a coverage-guided sidecar: random fuzzing
combined with disciplined handler contracts and stateful invariants is
sufficient to find non-trivial bugs.

#### Project-config validation rules

| Code  | Binding | Meaning |
|-------|---------|---------|
| `F2`  | Packaging | `lean.numerics` must be `nat`, `overflow-wrap`, or `overflow-panic` when set; `lean.intrinsics` must be `opaque` or `executable` when set; `lean.sha256` must be `opaque` or `concrete` when set. |
| `F4`  | Packaging | Imported library file declares `entity` / `test` / `fuzz` / `invariant` (list the file under `sources:` instead). |
| `F5`  | Packaging | A yaml `imports:` path or a bare in-language `import` did not resolve against the first search directory or any `library_paths` root. |
| `F6`  | Packaging | EVM project config disables CREATE2 factory deploy. |
| `F7`  | Packaging | *(warning)* `project.yaml` key that no config field reads (top level or inside a known block), or `fuzz.shrink` (accepted but has no effect). |
| `F8`  | Packaging | `lean.external_calls`: a summary that is not `havoc_all` / `havoc_others` / `nondet` / `unreachable`, or a `routes` key that does not name an entity (extern or program) and one of its routes; *(warning)* `nondet` over a route that is not a `view`. |
| `F9`  | Packaging | Upgradeable entities (`evm.uups_entities`, `evm.erc1822_entities`, `evm.implementation_initial_state`, target `evm`): an entity that is not in the program or is listed twice, `evm.allow_constructor_payable` not `false`, or an initial-state entry on an entity that is not listed, an unknown or identity member, a member that is not an unsigned integer, a value that does not fit, or an event that does not take exactly one parameter of the member's type. See [Upgradeable entities (EVM)](#upgradeable-entities-evm). |

---

## Validation Rule Reference

Consolidated reference for every diagnostic code emitted by
`cambrian-transpiler`. Errors short-circuit codegen; warnings do not.
Test-, invariant-, and project-config-specific codes are cross-linked
to their full sections above.

Every table carries a **Binding** column — where the rule runs in the
(domain × language) dispatch matrix:

- **Universal** — kernel semantics; runs for every target and in target-less
  `--validate` mode.
- **Targeted** — runs for every concrete target, but needs to know which one
  (skipped in target-less mode).
- **Domain EVM** — world-model rules of the EVM domain, shared
  by every core on that domain (e.g. Domain EVM = `--target evm` *and*
  `--target lean`).
- **TVM construct** / **non-EVM** — rejection of one domain's constructs on
  every domain that does not model them.
- **Solidity** / **Lean** — carrier-language expressivity of a single core.
- **Lean-EVM pair** — contract of one specific (domain, language) adapter.
- **Packaging** — `project.yaml` checks, run by the project loader outside
  the rule registry.

Codes that only other targets can raise (`E12`, `E24`, `I7`, `I20`, `L20`, `V79`,
`W11`) and the coverage settings of other targets (`F1`, `F3`) are not listed.

### V — entity / route / member rules

| Code  | Severity | Binding | Meaning |
|-------|----------|---------|---------|
| `V1`  | error    | Universal | Member transform `in <route>` references an unknown route. |
| `V2`  | warning  | Universal | Route has no member transforms and an empty body (likely a stale stub). |
| `V3`  | error    | Universal | Temporal `^name` reference is unknown, or a temporal cycle exists between members within a single route. |
| `V4`  | error    | Universal | `pure fn` references state, `msg::*`, `sys::*`, temporals, macros, or impure `evm::*` intrinsics. |
| `V7`  | error    | Universal | Constant value is not a literal expression. |
| `V8`  | error    | Universal | Undefined identifier / function / macro / temporal reference. |
| `V9`  | error    | Universal | `view` route modifies state (has member transforms). |
| `V10` | error    | Universal | `pure` route modifies state (has member transforms). |
| `V11` | error    | Universal | `pure` route uses an impure construct (`msg::*`, `sys::*`, members, sends, deploys, effects, var calls, `call` to private routes, the world-reading `evm::balance` / `evm::codeSize` / `evm::blockhash` as in a `pure fn` (V4), ...). |
| `V12` | error    | Universal | An init/constructor route (`init` keyword or route named `constructor`) declares a return type. |
| `V13` | error    | Universal | Duplicate phase name within a phased route. |
| `V14` | error    | Universal | Member has unphased transform on a phased route, or a phased transform on an unphased route. |
| `V15` | error    | Universal | Member transform references an unknown phase tag. |
| `V16` | error    | Universal | Identity member declares transforms (identity fields are static, set at deploy time). |
| `V17` | error    | Universal | Identity member declares a default value. |
| `V20` | error    | Universal | Empty-string literal compared with an `address` value (`addr == ""`); use `msg::int` or compare with a real address. |
| `V21` | error    | Universal | `use <ns>` import names an unknown SDK namespace. EVM and Lean programs need no `use` line. |
| `V22` | error    | Universal | `<ns>::name(...)` used without the corresponding `use <ns>` import, or an `evm::` action other than `evm::upgradeTo` / `evm::upgradeToAndCall` (`evm::` needs no import). |
| `V23` | error    | Universal | Named send / var call to an untyped `address`, or to an unknown route on the resolved entity (real or `extern`). A destination is typed when it is an `Address<E>` value, an element of a `Vec<Address<E>>` / value of a `HashMap<_, Address<E>>`, a route `let` bound to one, or an `if` whose branches are both typed with the same `E`. A name means its innermost declaration: a route `let` or `for` binding hides a parameter, which hides a member, so an untyped `address` parameter, `let` or loop variable named like a typed member is untyped (a `for` binding over a `Vec<Address<E>>` is typed `E`). `msg::sender` is typed by a `where msg::sender == E.address()` clause; under `&&` either side may establish it, under `||` both sides must name the same `E`. |
| `V24` | error    | Universal | `var x = <route>(...) ~> dest` targets a route with no return type. |
| `V25` | error    | Universal | `var x = ...` shadows a route parameter or state member, or duplicates a previously defined `var`. |
| `V26` | error    | Universal | `var` referenced from a member transform that runs in the same or earlier phase as the var definition. |
| `V27` | error    | Universal | Route-level `where` clause references a `var` defined inside the body (vars don't exist yet at route entry — move the check into a per-phase `where`). |
| `V28` | error    | Universal | Per-phase `where` on phase `Pᵢ` references a `var` defined in the same phase or a later phase (only earlier-phase vars are in scope). |
| `V29` | error    | Universal | `for` loop body contains a forbidden action: capturing var-call (`var x = msg(args) ~> dest`), or `return(...)`. |
| `V30` | error    | Universal | `extern entity Name { ... }` is duplicated within the program, or collides with a real `entity Name`. |
| `V31` | error    | Universal | Duplicate route name inside an `extern entity` block. |
| `V32` | error    | Universal | `deploy Entity(args)` arity does not match the target entity's constructor surface (`identity_member_count + init_route_param_count`). Skipped for `extern entity` and unknown targets. |
| `V33` | error    | Domain EVM | `from Entity(args)` arity must match the target entity's identity-member count. Skipped for `extern entity` targets. |
| `V34` | error    | Universal | `emit Name(...)` or `expect emit Name(...)` references an undeclared event. |
| `V35` | error    | Universal | `emit` / `expect emit` passes a different number of arguments than the event declares. |
| `V36` | error    | Domain EVM | An event declares more than three `indexed` parameters. |
| `V38` | error    | Universal | `throw Name(...)` (action, or a `where` / `from` annotation) references an undeclared error. |
| `V39` | error    | Universal | `throw Name(...)` passes a different number of arguments than the error declares. |
| `V40` | error    | Domain EVM | `receive` / `fallback` route with parameters, a return type or a `view` / `pure` modifier, or a `receive` without `accept`. |
| `V41` | error    | Domain EVM | Entity declares more than one `receive` or more than one `fallback` route. |
| `V42` | error    | Universal | Route body contains `return(<value>)` but declares no `-> T` return type. A bare `return` / `return()` (no value) is a valid early exit and is exempt. |
| `V43` | error    | Universal | Temporal `^member` in a route-level or per-phase `where`, a `from` clause, or a member default. Transforms and route actions read `^member` (see Temporal References). |
| `V44` | —        | — | *Reserved* for if-scoped `let`/`var` escape. |
| `V45` | warning / error | Universal | Route contains more than one `deploy Entity(...)` for the same entity name: compared by **identity values**, not argument text: **error** when two deploys that can both run produce the same identity tuple (same CREATE2 address, so the second always reverts; e.g. `Vault(0)` vs `Vault(0+0)`, the same captured `let`, or two deploys of a singleton); **warning** when the identities may differ, or a deploy sits in a loop. Deploys in mutually exclusive `if` / `match` branches are not compared. |
| `V46` | —        | — | *Retired.* Untyped `let` bindings of address-shaped literals are no longer linted; use `as address`, a typed `let`, or call-site parameter typing. |
| `V47` | warning  | Universal | Match arm is unreachable after a catch-all (`_` / bare identifier), duplicates a prior literal / `none` / nullary enum variant arm, or is a catch-all after arms that already cover every case (all enum variants, `some` + `none`, `true` + `false`). Lean drops such a dead catch-all, which it would otherwise reject as a redundant alternative. |
| `V48` | error    | Universal | Expression `if` without `else` in a value-required context (transform body, `return` payload, `let` RHS, call/send/deploy args, match-arm body, …). Statement `if cond => […]` is exempt. |
| `V49` | error    | Universal | Bare stdlib call (`min`, `pow`, `sha256`, …) without `std::math::` / `std::str::` / `std::crypto::` prefix, in entity bodies and `pure fn` bodies. A user `pure fn` with the same name is allowed; `std::math::<name>` always calls the standard function. |
| `V50` | error    | Universal | Member transform assigns incompatible types. String↔numeric mismatches require an explicit `std::str::parse_*` / `std::str::format` bridge. `address` vs `Address<Entity>` (and `Address<A>` vs `Address<B>`) require a typed-address conversion — diagnostics preserve the `Address<Entity>` spelling. Type aliases are unfolded before comparing. |
| `V51` | error    | Universal | Unused `let` binding in a route body or `pure fn` body — reference the bound name in a later action/expression in the same scope, or remove the `let`. In a phased route, a top-level `let` is in scope for every later phase (codegen hoists cross-phase bindings to function scope), so a read from a later phase's actions or `where` clause counts as a use; `let`s inside nested `if`/`for`/`rescue` blocks stay block-scoped. |
| `V52` | error    | Universal | Record type participates in a cycle of strict field references (no `Option` / `Vec` / `HashMap` indirection), **or** a type alias unfolds forever (`type A = B; type B = A`, `type A = A`, `type A = Option<A>`). Alias cycles are not broken by `Option`/`Vec`/`HashMap`. Such types are uninhabitable for default construction (Lean/EVM backends would recurse forever). On Solidity a cycle through `Option`, or one through an enum, is **X01**. |
| `V53` | error    | Universal | Nested pattern under `let some(<pat>)` — the inner pattern must be a plain identifier (or `_`). Nested patterns are not supported and would otherwise be emitted as a binder name. |
| `V54` | error    | Universal | Route body mixes phase blocks and bare actions (use a fully phased or fully unphased body). |
| `V55` | error    | Universal | `using` method name collides with a built-in for the receiver type (`Vec` / `HashMap` / `String` / `Address`), e.g. `String::len` / `split` / `is_empty`, `Vec::length` / `is_empty`. |
| `V56` | error    | Universal | `using { fn } for T;` or `using Lib for T;` references an undeclared `pure fn` or `library`. |
| `V57` | error    | Universal | `using` referenced `pure fn`'s first parameter type does not match the `for` type. |
| `V58` | error    | Universal | `deploy { ... }` in an invariant must contain exactly one address. |
| `V59` | error    | Universal | `deploy { ... }` is forbidden on multi-entity (`for { … }`) invariants. |
| `V60` | error    | Universal | Multiple `from` clauses on one route must share the same `: throw` annotation (no mixed numeric / named throw codes). |
| `V62` | error    | Domain EVM | `msg::sender` appears in the init/constructor route (member transform or route body). Under factory CREATE2 deploy, `msg::sender` is the factory address, not the external deploy caller — use an explicit constructor parameter and pass it via `factory.deploy*(...)`. |
| `V63` | error    | Domain EVM | Init/constructor route lacks `#[factory_only]`. Single-file mode validates the same CREATE2 model as a project; there `V62` / `V63` are warnings. |
| `V64` | error    | Universal | `#[factory_only]` appears on a route other than the init/constructor route. |
| `V65` | error    | Universal | Arithmetic `+` / `-` / `*` / `/` / `%` (and wrapping variants) where either operand infers `Option<_>`. |
| `V66` | error    | Universal | Non-exhaustive `match` without a `_` / binding arm: an enum variant, `some` / `none`, or `true` / `false` is not covered, or integer-literal arms have no catch-all. |
| `V67` | error    | Universal | Route declares `-> T` but never returns a value (and never throws), or some path through the body ends without `return(value)` / `throw` (a statement `if` whose branches return needs an `else` or a trailing `return(...)`), or a returned value / `pure fn` result has a different category (numeric / `String` / `bool`) than the declared type. |
| `V68` | error    | Universal | Record literal `R { … }` sets a field twice, names a field `R` does not have, or omits a field (use `base { field: v }` to update an existing value). |
| `V69` | error    | Universal | Mixed-sign operator has no supported lossless common carrier: arithmetic with unsigned u128/U256, or comparison with unsigned U256. Use an explicit, value-appropriate cast when intended. |
| `V70` | error    | Universal | Member transform `in r(a, b)` binds a different number of parameters than route `r` declares. Bind all of them (`_` for unused ones) or none (`in r()`). |
| `V71` | error    | Universal | Entity declares more than one init/constructor route (`init` keyword or route named `constructor`). Multi-init flows must use separate entities. |
| `V72` | error    | Universal | Numeric `throw N` / `: throw N` / `expect throw N` with **N ≥ 90000** in author `.cam` (platform range reserved; use `expect throw platform::Name` in tests). |
| `V73` | error    | Universal | Static `deploy X = Entity(...)` followed by `call X.constructor()` (or init route) on the same binding — duplicate factory init. |
| `V74` | error    | Universal | `expect throw platform::Name` where `Name` is not in the [platform throw table](#platform-throw-codes-90000). |
| `V75` | error    | EVM domain | Constructor `from` is not an identity-bound deployment authority supported by the shared resolver, or lacks a uniform explicit numeric rejection code. Constructor `from` authenticates the logical caller of `factory.deploy*` in addition to the factory owner-or-deployed check. |
| `V76` | error    | Universal | `.push` appears anywhere other than the tail of a member transform on the `Vec` member it pushes to (inside a `let`, on another member, in a route, `pure fn`, constant, or default). Backends lower `push` only as that tail append. |
| `V77` | error    | Universal | Entity declares two members with the same name (whatever their types or `identity` flag). |
| `V78` | error    | EVM domain | A storage map is used as a value outside its member transforms (`let y = m`, `m.insert(…)` in a route, an inner map `m[k]` of a nested map, a map in a send / `return` / `emit` / record value; in a `pure fn`, a map result not taken from a storage parameter, a `let`-bound map, or a map inside another parameter / result type). Read entries in place, pass the map to a `pure fn` storage parameter, or update it in its transform. See [Storage maps are not values](#storage-maps-are-not-values-v78-evm-and-lean). |
| `V80` | error    | Universal | A member declares more than one transform for the same route (and phase). Merge them into one expression; several transforms of one member never compose. |
| `V81` | error    | EVM domain | A `msg { sender: … }` is in force for an init call of the subject that deploys it (the body's first, or one after deploys expected to throw) in a `test` / `fuzz` / `property`, and the call does not expect `throw platform::FactoryUnauthorized`. That call is the factory deploy, which refuses any sender but the test contract before the init route runs. Set the sender after the first successful init call. See [Init route and `msg { sender }` ordering](#init-route-and-msg--sender--ordering). |

### E — EVM-domain / Solidity-language compatibility rules

Dispatch is by rule binding.
Despite the shared `E` prefix, these rules split into three groups:

- **TVM construct** (`E01`–`E04`, `E06`, `E10`, `E11`, `E13`–`E15`, `E26`): a
  construct of the TVM message model (`gosh::*`, `msg::pubkey`/`currencies`/`body`,
  `sys::pubkey`/`seqno`, test `registry`, platform effects, bounce handling)
  used on `--target evm` or `--target lean`. These constructs are outside
  this reference; the rows below exist so the diagnostics can be looked up.
- **Domain EVM** (`E09`, `E16`, `E22`; also `V33`, `V36`, `V40`, `V41`, `V62`, `V63`, `V81`):
  genuine EVM world-model rules, shared by every EVM-domain core (factory
  deploy: **V62** `msg::sender` in init route, **V63** missing `#[factory_only]`,
  **V81** a test sender in force for the factory deploy).
- **Solidity** (`E07`, `E08`, `E17`–`E21`): SolidityCore expressivity —
  fire only for `--target evm`, not `--target lean`.

Most warnings mean codegen still produces something runnable with caveats;
`E03`/`E04`/`E12`/`E13`/`E14`/`E15`/`E16`/`E22`/`E26`/`E27` are hard errors.
Event/error rules **V34**/**V35**/**V38**/**V39** are universal; **V36**
(indexed-param limit) is Domain EVM (see Events, Custom Errors, and
Receive/Fallback above).

| Code  | Severity | Binding | Meaning |
|-------|----------|---------|---------|
| `E01` | warning  | TVM construct | `use gosh`: `gosh::*` namespace has limited EVM support; most calls become no-ops. |
| `E02` | warning  | TVM construct | `gosh::<name>(...)` action has no EVM equivalent (lowers to a no-op comment). |
| `E03` | error    | TVM construct | `msg::pubkey` is TVM-specific (no EVM equivalent). |
| `E04` | error    | TVM construct | `msg::currencies` is TVM-specific (ECC-7 currency map). |
| `E06` | warning  | TVM construct | `gosh::setcode` / `gosh::setCurrentCode`: on-chain code upgrades not supported on EVM. |
| `E07` | error / warning | Solidity | **Error** on bare closure-as-value or bare `Range` outside `for` or an iterator chain (not lowerable; mirrors Lean L2). **Warning** on unsupported iterator-method chains inside `for` / `.fold`. Fused `.filter().map()` chains ending in `.fold(..)` or `.collect()`, over a `Vec`, a map or a `start..end` range, still lower. |
| `E08` | warning  | Solidity | Payload-bearing user enum variant lowers to a tagged-union struct (one slot per payload position; see §EVM lowering: tagged-union enums above). |
| `E09` | warning  | Domain EVM | `from`-clause sender verification maps to `require(msg.sender == ...)` on EVM. |
| `E10` | warning  | TVM construct | Test `registry { ... }` block is TVM-specific, skipped on EVM. |
| `E11` | error    | TVM construct | `expect effects [...]` references a TVM platform effect, which has no EVM counterpart to observe. |
| `E13` | error    | TVM construct | `msg::body` is TVM-specific (raw inbound cell). |
| `E14` | error    | TVM construct | `sys::pubkey` / `sys::seqno` are TVM-specific. |
| `E15` | error    | TVM construct | `gosh::<name>(...)` in *expression position* has no EVM equivalent (move to action position or guard behind a target check). |
| `E16` | error    | Domain EVM | `<ns>::name(...)` namespace has no EVM lowering, or `address_of <Entity>(...)` was used where CREATE2 addresses are not emitted, or `encode<...>(...)` was used in entity / route bodies (test-only), or `evm::<name>` is not a supported intrinsic / arity, or `msg::<x>` / `sys::<x>` has no EVM lowering, or a send option other than `value` (plus `data` / `payload` on a raw transfer). |
| `E17` | error    | Solidity | HashMap member-transform body shape is unrecognised (would emit a no-op). Use `m.insert(k, v)` / `m.update(k, v)` / `m.remove(k)` (optionally inside `if`, `block`, or `let`). **Also** an error when a non-constructor transform resets the map (`{}`, `HashMap::new()`, or `{}.insert(…)`): an empty map is only valid in the constructor's transform. Every operation acts on the member itself (or a `let` alias of it): `n.insert(…)` in `m`'s transform and `m[k].insert(…)` are refused; write a nested map through its value, `m.update(k, m[k].update(j, v))`. On EVM a write that replaces a whole nested map (`m.update(k, m[j])`, `m.update(k, {}.insert(…))`) is also refused: a Solidity mapping can be neither copied nor cleared. |
| `E18` | error    | Solidity | Tuple type used outside a multi-return position (would silently erase to `bytes`). Define a `record` instead. |
| `E19` | error    | Solidity | Generic type other than `Vec`, `HashMap`, `Option` has no EVM lowering. |
| `E20` | error    | Solidity | Bare type identifier does not resolve to a primitive, record, enum, or alias visible from EVM (would erase to `uint256`), or names a program alias whose target the entity shadows with its own record or enum of the same name (the EVM output cannot tell the two apart). |
| `E21` | error    | Solidity | `as <Type>` cast target is not in the supported set (`u8`–`U256`, `i8`–`i256`, `bool`, `address`, `pubkey`). |
| `E22` | error    | Domain EVM | Typed send targets an entity name that's neither in the project nor declared via `extern entity`. |
| `E23` | —        | —        | **Retired**. Refused tuple destructures whose slots the legacy EVM printer could not type, including `std::math::divmod` / `minmax` / `muldivmod` and library calls. The checked IR types every slot; a right-hand side it cannot type is a checker error (Y05, or X01 for a form with no lowering). |
| `E25` | error    | Domain EVM | `std::*` call is outside the standard-library allowlist (on EVM it would otherwise lower to a silent `0`). |
| `E26` | error    | TVM construct | `rescue` / `recover` bounce handling has no EVM/Lean analogue and no try/catch lowering. |
| `E27` | error    | Solidity | Expression codegen had no lowering for a shape and substituted the literal `0` for it. Raised before any file is written, so a refused program leaves no output; the report names the generated file and line. Known gap: a `pure fn` that iterates the keys of a map row (`count(m[k])` where `count` folds over `r.keys()`). |
| `E28` | error    | Domain EVM | Method with no Solidity or Lean lowering: `Option` `.unwrap()` / `.unwrap_or()` / `.expect()` / `.is_some()` / `.is_none()`, collection `.get()` / `.set()`. The message names the supported spelling. |
| `E29` | error    | Solidity | `view` route body contains a named send, value transfer, `deploy`, `emit`, or platform effect; Solidity rejects these in a `view` function. (Lean threads the world through views and accepts them.) |
| `E31` | error    | Domain EVM | Constant evaluation failed in a constant or a checked `pure fn`: integer literal arithmetic divides or takes a remainder by zero, or overflows 256 bits (`1 / 0`, `7 % 0`, `1 << 256`, a sum or product above `2^256 - 1`). Literals cast to one integer type are evaluated the same way: `(1 as u8) / (0 as u8)` is E31. |
| `E32` | error    | Domain EVM | Upgrade action (`evm::upgradeTo` / `evm::upgradeToAndCall`) in an entity that is not listed in `evm.uups_entities` / `evm.erc1822_entities` (always, in single-file mode), with the other policy's action, with an arity other than 2, or in a view, pure or constructor route; a reserved member or route name in an upgradeable entity; an identity member that is not one static ABI word. |
| `E33` | error    | Domain EVM | A source name the EVM output already declares: the factory, forge-std and generated test names at file scope, and `_factory`, `_initialized`, `_cam*`, map and `Vec` member companions and a generated `initialize` in an entity; also a record or enum named like an `Option` carrier (`Option_T`, `Option_T_Tag`) the output declares in its scope or that its entity's contract uses. See [Solidity-reserved name mangling](#solidity-reserved-name-mangling). |
| `E34` | error    | Targeted | `on revert throw …` outside its scope: on a raw transfer or `deploy`, on an untyped receiver, a private route, or a reply that is not a static scalar. |

### Y — type errors

Raised by the type checker on both targets (EVM and Lean), over constants, `pure fn`s
(free and `library`), route bodies, member transforms and specification expressions.

| Code | Severity | Binding | Description |
|------|----------|---------|-------------|
| `Y01` | error    | Domain EVM | A value of the wrong type: `expected T, found U`, an integer literal that does not fit its type (`const X: u8 = 300`, also through a cast: `300 as u8`, an `as address` literal wider than 160 bits), checked arithmetic on unsigned literals cast to one type whose result does not fit it (`(255 as u8) + (1 as u8)`), an `expect return (a, b, …)` whose length is not the call's tuple result, branches of different types, an implicit narrowing (needs `as`), `none` whose type cannot be inferred, or `""` where an address is expected (in routes and `pure fn`s). |
| `Y02` | error    | Domain EVM | Unknown name, field, variant, method, function or type. |
| `Y03` | error    | Domain EVM | An operator or cast not defined for its operand types (`bool < bool`, `a < b` on addresses, `a == ""` on an address, `==` between `Address<A>` and `Address<B>`, `x as Address<I>` when the entity of `x` lacks a route of the `extern entity I` or `I` is not one, in routes and `pure fn`s; `==` against `""` on an address member or `msg::sender` in a route `where` clause, `if` condition or member transform stays **V20**), or integer operands with no common type. |
| `Y04` | error    | Domain EVM | Wrong number of arguments to a function, or of payload values for an enum variant. |
| `Y05` | error    | Domain EVM | A `match` pattern that cannot match its subject's type, or a `match` with no arms. |

### X — valid Cambrian the target does not support

| Code | Severity | Binding | Description |
|------|----------|---------|-------------|
| `X01` | error    | Solidity, Lean | Valid Cambrian the target cannot lower. On Solidity: a checked `pure fn` or route uses `std::str::parse_*` other than as a `match` subject, `none` of an `Option` whose payload is a record, enum or tuple, signed operands to the unsigned-only `std::math` helpers, or a sign-changing cast it cannot express; an entity or library that uses a program type alias whose type mentions a name the entity or library declares again (`type GlobalRow = Row` used in an entity with its own `Row`: Solidity spells the alias out); an entity whose own record or enum gives its contract an `Option` carrier of the same name as one a program type it uses needs; a record or enum that contains itself, directly or through `Option` (a Solidity struct has a finite size; `Vec` and `HashMap` break the cycle). On both: a route uses a form the route printer does not lower (a platform action of another target, a `from` or `deploy` naming an entity outside the transpiled program, `{}` as a map value outside a member reset, and similar); the message names the form. On Lean also a `pure fn`, member transform or member key list the checked printer cannot lower (for example `let some(..)` / `let none` in a `pure fn` — use `match` — or a fold over a map field of a record parameter), and a specification expression it cannot print. On Solidity also a route whose member write Solidity cannot store whole (a `Vec` of records is cleared and refilled one record at a time), and a test, fuzz, property or invariant expression the Foundry test contract cannot read: a whole map, `Vec`, record or tuple member (read an element, a key or the length instead), or a `pure fn` given another contract's storage map; also a `with` / `init` pin, or an invariant `forall` start state (`init { m: * }`, `init { * }`), on a member whose type, once its aliases are resolved, is not one storage word (`String`, `bytes`, a `Vec`, an `Option`, a record, a payload enum, a tuple); a map pin on a map whose constructor writes entries but that keeps no key list (the harness cannot find the entries the pin replaces); and a pin on a `String`- or `bytes`-keyed map that keeps a key list. |
| `X02` | error    | Domain EVM | An `expect effects` element the Foundry harness or the Lean call log cannot name: a typed send naming a private route or not resolving to exactly one route, `deploy Entity(args)` of an unknown entity or with the wrong argument count, or `expect effects` after a `deploy x = …` test step. |

### L — Lean-language / Lean-EVM-pair rules

LeanCore expressivity (`Language(Lean)`) and Lean×EVM adapter contracts
(`Pair(Evm, Lean)`).

| Code  | Severity | Binding | Meaning |
|-------|----------|---------|---------|
| `L1`  | error    | Lean | Unsupported generic beyond `Vec` / `HashMap` / `Option`. |
| `L2`  | error    | Lean | Bare closure-as-value or unsupported fold accumulator (e.g. in-memory `HashMap`). |
| `L5`  | error    | Lean | `expect throw N` targets a route that is total under the project's profile and numerics (no `where` / `throw` / failing CALL; checked arithmetic, `std::math::{pow,abs,muldiv,muldivmod}` in route actions, and a `std::math` result that may not fit in a member transform count under `overflow-panic`, division by zero and narrowing under BitVec numerics; an init call under another sender meets the factory owner check, and a call that may carry a non-zero `msg { value }` to a non-payable route meets the value check) — theorem would be vacuous. After a `deploy p = E(..)` step the target is `E`'s init route; after `call p.r(..)` it is `r` on the deployed `E`. |
| `L6`  | error    | Lean | `expect return …` targets a route with no `return_type`. |
| `L7`  | error    | Lean | `skip from` is not supported on Lean: remove it, or satisfy the route's `from` clause. |
| `L8`  | error    | Lean-EVM pair | Typed send dest does not statically resolve to an in-program `Entity.address(...)` / `addressOf`. |
| `L9`  | error    | Lean-EVM pair | Capturing self-call (`var x = r(..) ~> Self.address(..)`) to a route that can fail, from a route that is not a fail surface (`where`/`throw`). "Can fail" is the same predicate as L5, under the project's profile and numerics. `rescue` is E26, not a workaround. |
| `L10` | —        | — | **Retired**. Calls outside the program go through the Lean host, whose `havoc_all` default over-approximates reentrancy. |
| `L11` | error    | Lean-EVM pair | Fire-and-forget self-send or `call` to a route that can fail (the L5 predicate, under the project's numerics), from a route that is not a fail surface. |
| `L13` | error    | Lean | `std::crypto::*` (and similar) has no Lean lowering. |
| `L14` | error    | Lean | Bare type identifier does not resolve to a primitive, record, enum, or alias visible from Lean (would emit an opaque identifier and only fail at `lake build`). |
| `L15` | error    | Lean | HashMap member-transform body shape is unrecognised (would lower to an ill-typed or silently wrong member def). Use `m.insert(k, v)` / `m.update(k, v)` / `m.remove(k)` (optionally inside `if`, `block`, or `let`). Also rejects a map reset outside the constructor's transform. Mirror of Solidity `E17`. Every operation acts on the member itself (or a `let` alias of it): `n.insert(…)` in `m`'s transform and `m[k].insert(…)` are refused; write a nested map through its value, `m.update(k, m[k].update(j, v))`. |
| `L16` | error    | Lean | Namespaced call (`std::…` / `evm::…` / other) with this name/arity has no Lean lowering (would emit `Cambrian.Unsupported` into a value slot), including unsupported `evm::<name>` intrinsics and `msg::<x>` / `sys::<x>` fields the Lean model does not carry. `std::crypto::*` stays **L13**. |
| `L17` | error    | Lean | Identity member type has no lossless identity encoding (record, tuple, payload enum, `String`, collection, unknown type). |
| `L18` | error    | Lean | A route throws a declared error whose parameter type has no exact Lean payload encoding (`HashMap`, tuple, recursive or unknown type). Lean compares error payloads exactly, so parameters must be scalars, `String`, `bytes`, records, `Vec`, `Option` or enums of those. |
| `L19` | error    | Lean | A specification expression (member default, `with` / instance pin, `ctx` pin, call or deploy argument, `let`, `assume`, `bound`, `skip if`, `advanceTime`, any `expect` value, invariant `check` / `track` / `derived` / `construct` argument) can fail on EVM: division or remainder by a non-constant, a narrowing cast, checked arithmetic under `lean.numerics: overflow-panic`, or a `pure fn` doing one of these. Lean evaluates these positions without a failure path, so the failure would become an ordinary value. Under the default `lean.numerics: nat` these are total, so L19 does not fire for them. A query of a route that can fail (`v.held()` where `held` can revert) is a failure in every numerics: in an invariant `check` or an `expect` condition the statement requires each query it evaluates to succeed (`Cambrian.RouteResult.okAnd`), as a reverting view fails the check on EVM; in any other position it is L19. |
| `L21` | error    | Lean | Upgrade action (`evm::upgradeTo` / `evm::upgradeToAndCall`): the Lean model has one code version per entity. |

### T — `test` block rules

Full discussion in [§ Testing](#testing). Quick reference:

| Code  | Severity | Binding | Meaning |
|-------|----------|---------|---------|
| `T1`  | error    | Universal | `test "..." for Entity` (or `invariant` / `fuzz` `for`) references an unknown entity / instance. |
| `T2`  | error    | Universal | `call <route>(...)` references an unknown route on the entity. |
| `T3`  | error    | Universal | `call <route>(...)` arity does not match the route signature. |
| `T4`  | error    | Universal | `with { field: ... }` / `expect state { field: ... }` references a non-member field. |
| `T5`  | error    | Universal | `expect <kind>` appears before any `call`, or `expect return` directly follows a `deploy` (a deploy has no return value). |
| `T6`  | error    | Universal | `test "..."` body contains no `call`. |
| `T8`  | warning  | Universal | `<ns> { ... }` context block uses an unknown namespace (known: `msg`, `sys`). |
| `T9`  | warning  | Universal | `registry <Entity> { ... }` references an entity not declared in this program. |
| `T10` | error    | Universal | `property` parameter name collides with an entity member, or a `let` shadows a parameter. |
| `T11` | error    | Universal | `bound` used in a property body (belongs in a `fuzz` instance); **or** an instance binding references an undeclared / duplicated parameter; **or** `bound`/`assume` used inside a regular `test` block. |
| `T12` | error    | Universal | `assume <expr>` body must be a boolean expression; **or** used inside a regular `test` block. |
| `T13` | —        | — (folded into `W7`) | *Not emitted as a separate code.* Property parameter types unsupported by the selected backend produce a `W7` fallback-strategy warning instead of a hard error. |
| `T15` | error    | Universal | `skip if` used outside an invariant `action { ... }` body. |
| `T16` | error    | Universal | `advanceTime(...)` used outside an invariant action body (requires `#[with_time]` on the invariant). |
| `T17` | error    | Universal | Instance binding form mismatch — `test` requires `p: value`, `fuzz` requires `p in lo..hi`. |
| `T18` | error    | Universal | A `test` instance must bind every property parameter to a concrete value. |
| `T19` | error    | Universal | Forall marker `field: *` in `with { ... }` references a field that is not an entity member (properties and invariants). |
| `T20` | error    | Universal | Context parameter `msg::x` / `sys::x` in a `ctx { ... }` block uses an unknown name (allowed: `msg::{sender,value}`, `sys::{now,timestamp,chainid,chain_id,block_number,blockNumber,balance,origin}`). |
| `T21` | error    | Universal | A field is both pinned (`field: v`) and forall-ized (`field: *`) in the same `with { ... }`. |
| `T22` | error    | Universal | Context parameter (`msg::x` / `sys::x`) declared in `with { ... }` / `init { ... }`; context belongs in a dedicated `ctx { ... }` block. |
| `T23` | error    | Universal | Context parameter declared more than once in the same `ctx { ... }` block. |
| `T24` | error    | Universal | `deploy <b> = <Entity>(...)` names an undeclared entity. |
| `T25` | error    | Universal | A `deploy` binding name is rebound within one body. Also: `#[instantiates("")]` with an empty stem. |
| `T26` | error    | Universal | `deploy` constructor arity mismatch. Also: an `#[instantiates]` stem that several catalog declarations match. |
| `T27` | error    | Universal | A field seeded in `deploy ... with { ... }` is not a member of the deployed entity. |
| `T28` | error    | Universal | `call <b>.<route>(...)` on a name no earlier `deploy` bound. Also: a linked `property` whose parameters differ from its catalog property. |
| `T29` | error    | Universal | `call <b>.<route>(...)` route unknown on the peer, or arity mismatch. Also: an `#[instantiates]` stem not found for the entity. |
| `T30` | error    | Universal | Typed spec `let name: Type = expr`: duplicate binding, parameter shadow, or initializer not assignable to `Type`. |
| `T31` | error    | Universal | A `fuzz` / invariant `bound` range with literal endpoints is empty. |
| `T32` | error    | Universal | `#[instantiates]` on a multi-entity invariant. |
| `T33` | error    | Universal | `#[instantiates("STEM")]` names a catalog declaration of the wrong kind: `test` / `property` link a `property`, `invariant` links an `invariant`. |
| `T36` | error    | Universal | `expect emit` in a `property` body (it is allowed in `test` blocks only). |
| `T37` | error    | Universal | A linked `#[instantiates]` `test` or `property` replaces catalog calls or expectations: a linked `test` may add harness pins only, a linked `property` only `assume` / `bound`. |
| `T38` | error    | Universal | Boolean `expect <expr>` is not boolean-shaped (tuple, record, array, or empty collection); **or** it mentions `result` but the preceding route has no return type; **or** it mentions `result` when a parameter, `let`, or member of that name is in scope; **or** a step other than `expect <bool>` (a `let`, a `call` argument, another `expect` form) mentions the implicit `result`. `expect` before any `call` is still `T5`. |
| `T39` | error    | Solidity | `expect state` on a member with no public Solidity getter (`Vec`, a record holding a `Vec` / `HashMap`, a payload enum with a `Vec` payload, or a map to one), or on a whole record or tuple member. |
| `T40` | —        | —        | **Retired**: an unprintable `assume` is X01. |
| `T41` | error    | Universal | `expect throw Name(args)` with an undeclared error or the wrong arity, or two revert assertions after one call. |
| `T42` | error    | Targeted | Typed revert assertion (`expect throw Name(args)`, `expect panic C`) the target cannot check: off Foundry and Lean, after a Lean `deploy` step, or with an error parameter the target cannot compare (Foundry: aggregates; Lean: `HashMap`, tuple, recursive type). |
| `T43` | error    | EVM domain | A `msg` / `sys` step sets a field a test cannot set (`msg`: `sender`, `value`, `timestamp`; `sys`: `now` / `timestamp`, `balance`, `origin`, `block_number` / `blockNumber` / `number` / `logicaltime`, `chainid` / `chainId` / `chain_id`). |
| `T44` | error    | Universal | `expect emit` not followed by a `call`, or with a `deploy` between it and the call. |
| `T45` | error    | Universal | A step other than an `expect` between a `call` / `deploy` and its `expect throw` / `expect panic`. |

### I — `invariant` block rules

Full discussion in [§ Stateful invariant tests](#stateful-invariant-tests).
Cross-link table preserved unchanged here for completeness.

| Code  | Severity | Binding | Meaning |
|-------|----------|---------|---------|
| `I1`  | error    | Universal | `action <name>` references an unknown route on the entity. |
| `I2`  | error    | Universal | `action` parameter list does not match the target route's signature (arity / types). |
| `I3`  | error    | Universal | `check` expression is not boolean-shaped. |
| `I4`  | error    | Universal | Action body contains a forbidden statement (`call`, `expect*`, `let`); only `bound` / `assume` / `skip if` / `advanceTime(...)` are allowed. |
| `I5`  | error    | Universal | Invariant must declare at least one `action` and at least one `check`. |
| `I6`  | error    | Universal | `senders { ... }` entry is not an address/pubkey literal or constant identifier. |
| `I8`  | error    | Universal | Duplicate instance name within an invariant. |
| `I9`  | error    | Universal | Instance entity does not exist, or `action <inst>.<route>` references an undeclared instance. |
| `I10` | error    | Universal | Per-instance `init <inst> { field: ... }` references a non-member field. |
| `I11` | error    | Universal | In a multi-entity invariant, member references in `check`/`bound`/`assume` must be qualified `<inst>.<member>`. |
| `I12` | error    | Universal | `derived` query body may only contain `let` bindings (queries are pure view helpers). |
| `I13` | error    | Universal | Duplicate `track { let name = expr; ... }` binding within an invariant. |
| `I14` | error    | Universal | `exclude selectors { ... }` entry does not match a declared action route. |
| `I15` | error    | Universal | `trace::count(route)` / `trace::lastWas(route)` route is not a declared action, or the accessor name is not `length`/`count`/`lastWas`. |
| `I16` | error    | Universal | `trace::*` accessor used outside an invariant `assume`/`check` (e.g. in `bound`/`skip if`/`derived`/`track`, a route, property, or test). |
| `I17` | error    | Solidity | Invariant `check` the Foundry harness cannot run (neither the test contract nor the entity's test-only harness prints it), or that calls a state-changing route. Rewrite as a `view` route. Lean is exempt. |
| `I18` | error    | Domain EVM | Multi-instance invariant: two or more instances of the same entity without `identity` members, a duplicate identity tuple across instances, or a cyclic instance deploy-order graph. |
| `I19` | error    | Universal | Invalid invariant `construct(...)` clause (shape, arity, literal types, or conflict with `init` / forall pins / `ctx { msg::sender }`). |

### N — reserved names

| Code  | Severity | Binding | Meaning |
|-------|----------|---------|---------|
| `N4`  | error    | Universal | A source identifier starts with `__cbr_`, the prefix of compiler-generated names. |

### F — project-config rules

Mirror of [§ Project-config validation rules](#project-config-validation-rules).

| Code  | Severity | Binding | Meaning |
|-------|----------|---------|---------|
| `F2`  | error    | Packaging | Unknown `lean.numerics` (expected `nat` / `overflow-wrap` / `overflow-panic`), unknown `lean.intrinsics` (expected `opaque` / `executable`), or unknown `lean.sha256` (expected `opaque` / `concrete`). |
| `F4`  | error    | Packaging | Imported file declares `entity` / `test` / `fuzz` / `invariant`. |
| `F5`  | error    | Packaging | `imports:` or a bare `import "…"` did not resolve against `library_paths`. |
| `F6`  | error    | Packaging | `deterministic_addresses: false` on `target: evm` (CREATE2 factory deploy is mandatory). |
| `F7`  | warning  | Packaging | Unknown `project.yaml` key (ignored), or `fuzz.shrink` (no effect). |
| `F8`  | error / warning | Packaging | `lean.external_calls`: unknown summary or route key (error); `nondet` over a non-`view` route (warning). |
| `F9`  | error    | Packaging | Upgradeable-entity settings: unknown or duplicate entity, `allow_constructor_payable` not `false`, or an inadmissible `implementation_initial_state` entry. |

### W — non-fatal lints / warnings

| Code  | Severity | Binding | Meaning |
|-------|----------|---------|---------|
| `W1`  | warning  | Universal | Member has no transforms (dead state?). |
| `W2`  | warning  | Universal | Pure function is never called from any entity (or transitively from another reachable pure fn). |
| `W3`  | warning  | Universal | Constant defined on the entity is never referenced. |
| `W4`  | warning  | Universal | Duplicate `use <ns>` import. |
| `W5`  | warning  | Universal | `deploy <Entity>(...)` references an entity not defined in this program. |
| `W6`  | warning  | Universal | Deprecated TVM code-upgrade effect (`gosh::setcode` and similar); not applicable on EVM / Lean. |
| `W7`  | warning  | Targeted | Fuzz parameter has a type that the selected target's fuzz backend lowers via a fallback strategy (needs a concrete target to name the backend). |
| `W8`  | warning  | Universal | A `test` instance leaves a property-level forall **state** field (`m_count: *`) unpinned, so it falls back to the member default (a concrete `test` cannot quantify). |
| `W9`  | warning  | Universal | Entity-local `record` / `enum` / `type` shares a name with a program-scope declaration. The two are distinct types (Lean will not coerce them); lift one declaration or rename. |
| `W10` | warning  | Domain EVM | Route updates a balance / allowance member but has no `emit`; member transforms do not log. |
| `W12` | warning  | Universal | `#[instantiates("STEM")]` on a `property` or a same-name `invariant` adds nothing to the catalog declaration. |
| `W13` | warning  | Universal | Invariant constructor bootstrap without an explicit `deploy { ... }`: the constructor runs as the factory, unmatched address arguments get the harness address (informational). |
| `W14` | warning  | Universal | Invariant deploy address is also listed under `senders` (informational). |
| `W15` | warning  | Universal | Invariant `check` pins a member / view to a constant with `==` while a non-excluded `action` can decrease it (vacuous under fuzz). |
