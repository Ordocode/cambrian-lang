# Cambrian Transpiler

Transpiler for the Cambrian language. Two generation targets in this tree:

- **`--target evm`** — Solidity (`^0.8.24`) plus a Foundry test harness.
  Gap inventory: [docs/EVM_GAPS.md](../docs/EVM_GAPS.md).
- **`--target lean`** — Lean 4 + Lake project for formal verification
  (theorem statements; main proofs are `sorry` by policy). Layout and
  policy: [docs/LANGUAGE.md](../docs/LANGUAGE.md) (Codegen Mapping
  Summary and Lean `sorry` policy sections).

Default `--target` is `evm`.

## Quick start

```bash
cargo build --release -p cambrian-transpiler

./target/release/cambrian-transpiler input.cam -o output/ --target evm

./target/release/cambrian-transpiler input.cam -o build/lean --target lean
./target/release/cambrian-transpiler input.cam -o build/lean --target lean --check-lean
cd build/lean && lake build

./target/release/cambrian-transpiler --project project.yaml --check --diagnostic-format json
./target/release/cambrian-transpiler --version --json
```

## CLI flags

| Flag | Meaning |
|------|---------|
| `--help` / `-h` | Print usage and exit 0. |
| `--version` `[--json]` | Print compiler identity (`cambrian.build-identity/v1` when `--json`). |
| `--check` | Parse, validate, and run target-compat; do **not** codegen or write files. Does not require `-o`. Distinct from `--check-lean` (post-emit `lake build`) and `--dump-ast` (exits before validation). |
| `--diagnostic-format human\|json` | `human` (default) prints `error [CODE]: …` on stderr. `json` prints a single `cambrian.diagnostics/v1` envelope on stdout (exit code unchanged). |
| `--max-errors N` | Cap recovered parse diagnostics (default 32). |
| `--dump-ast` | Pretty-print the AST and exit (no validate/codegen). |
| `--check-lean` | After emitting a Lean project, run `lake build`. |
| `--project <yaml>` | Multi-file project. `--check` and `--diagnostic-format` apply. |
| `-o <dir>` | Output directory (ignored by `--check`). |
| `--target evm\|lean` | Backend. Default `evm`. |
| `--source-map` | Emit `.cam.map` JSON alongside generated code. |

## Architecture

```
.cam source
    │
    ▼
 Parser (LALRPOP)  → AST
    │
    ▼
 AST validation    → Diagnostics (V / E / Y / X / L / T / I / N / F / W)
    │
    ▼
 Checked IR        → typed constants, pure fns, routes
    │
    ▼
 Code generator
    ├── EvmSolidityBackend  → Entity.sol + Foundry tests
    └── LeanBackend         → Lake project (Prelude + Generated + Spec)
```

## Project structure

```
cambrian-transpiler/
├── Cargo.toml
├── build.rs                        # LALRPOP build script
├── src/
│   ├── main.rs                     # CLI
│   ├── ast.rs
│   ├── cambrian.lalrpop
│   ├── validate/                   # V1–V81, E01–E34, Y01–Y05, X01–X02, L1–L21, T1–T45, I1–I19, N4, F2–F9, W1–W15
│   │   ├── mod.rs                  # Orchestration, target compatibility, project-YAML rules
│   │   ├── entity.rs               # Entity / route / member rules (most V-codes)
│   │   ├── test_checks.rs          # `test` / `fuzz` / `invariant` blocks
│   │   ├── catalog_links.rs        # `#[instantiates]` merge
│   │   ├── upgrades.rs             # Upgradeable entities (E32, L21, F9)
│   │   ├── evm_names.rs            # Names the EVM output already declares (E33)
│   │   └── warnings.rs             # Lints
│   ├── ir/                         # Checked IR (types, casts, places, routes)
│   ├── target.rs                   # Target { domain, language } + capabilities
│   ├── project.rs                  # Multi-file project loader
│   └── codegen/
│       ├── mod.rs                  # Orchestration (EVM + Lean)
│       ├── solidity/
│       │   ├── core/               # Types, expressions, iteration, pure fns
│       │   └── evm/                # Entity, route, factory, upgrade proxies
│       ├── evm_test_codegen.rs     # Foundry harness
│       └── lean/
│           ├── core/               # Types, state, pure fns, HashMap, iteration
│           ├── checked/            # Checked IR → Lean
│           └── evm/                # World, host, sends, addresses, specs
└── tests/                          # Integration tests
```

`.cam` fixtures live in the repo-root `contracts/` directory.

## Validation checks

Full per-code descriptions: [docs/LANGUAGE.md → Validation Rule Reference](../docs/LANGUAGE.md#validation-rule-reference).

| Family | Range | Scope |
|--------|-------|--------|
| **V** | V1 – V81 | Entity / route / member / phase / `extern entity` / library / `std::` / `using` / factory deploy / `match` / record literals / numeric and return types |
| **E** | E01 – E34 | Cross-domain compatibility (TVM constructs rejected or warned on EVM), EVM and Solidity limits, constant evaluation (E31), upgradeable entities (E32), generated-name collisions (E33), `on revert throw` scope (E34) |
| **Y** | Y01 – Y05 | Type errors from the checker (constants, `pure fn`s, member transforms, routes) |
| **X** | X01 – X02 | Valid Cambrian the target does not support |
| **L** | L1 – L21 | Lean-target compatibility |
| **T** | T1 – T45 | `test` / `fuzz` / `property` |
| **I** | I1 – I19 | `invariant` (I17: EVM cannot lower this `check`; I18: multi-instance identity) |
| **N** | N4 | Source names that start with the reserved prefix `__cbr_` |
| **F** | F2, F4 – F9 | `project.yaml` (F6: EVM det policy; F7: unknown key; F8: `lean.external_calls`; F9: upgradeable entities) |
| **W** | W1 – W15 | Lints |

Frequently hit codes: `V27` / `V28` (a `where` clause references a `var`
captured in the same or a later phase — move the check to a per-phase `where`
on a strictly later phase), `V54` (a route body mixes phase blocks and bare
actions; use fully phased or fully unphased form), `Y01` (a type mismatch; a
value is never narrowed implicitly, so add an explicit `as uN`), `V51` (an
unused `let`), `V66` (a non-exhaustive `match`), `V72` (author throw codes stay
below 90000; the platform owns the rest), `X01` (the construct is valid Cambrian
but the selected target has no lowering for it).

TVM-only constructs (`gosh::*`, `rescue`/`recover`, …) still have rule codes:
on `--target evm` / `--target lean` they warn or error (E01–E04, E26, …). They
are not emitters in this tree.

## EVM target

State-machine codegen, payload-bearing enums, tagged-union `match`,
deterministic addresses + `CREATE2`, `extern entity`, auto-`payable`,
`for` / `.fold`, EIP-712 / EIP-2612 intrinsics, upgradeable entities behind
ERC-1967 proxies, revert mapping with `on revert throw`.

- **Gaps:** [docs/EVM_GAPS.md](../docs/EVM_GAPS.md)
- **Authoring:** EVM subsections of [docs/LANGUAGE.md](../docs/LANGUAGE.md)
- **Factory deploy:** entities deploy through the generated
  `CambrianFactory.deploy*` (CREATE2), and the generated Foundry unit, fuzz and
  invariant harnesses use the same factory. See
  [EVM_GAPS.md § 3.7](../docs/EVM_GAPS.md) and
  [LANGUAGE.md → Factory deploy](../docs/LANGUAGE.md#factory-deploy-msgsender-init-params-and-mint-recipients).
- **Upgrades:** [LANGUAGE.md → Upgradeable entities (EVM)](../docs/LANGUAGE.md#upgradeable-entities-evm).
- **Examples:** `examples/governor`, `examples/uniswap-v2` (EVM CREATE2 factory deploy)

## Lean target

- **Status:** single-entity translation, property theorems, abstract EVM
  world model, cross-entity sends, deploy, collections, `extern entity`,
  multi-entity invariants. Main theorems use `sorry` bodies.
- **Rejected on Lean:** `expect throw` against total routes (`L5`),
  `expect return` without a `return_type` (`L6`), `skip from` (`L7`), a call to
  a route that can fail from a route that is not a fail surface (`L9` / `L11`),
  `std::crypto::sha256` (`L13`), a namespaced call with no lowering (`L16`),
  upgrade actions (`L21`), and `rescue` / `recover` (`E26`).
- **Calls outside the program** (`extern entity` routes, raw transfers to unknown
  addresses) go through `Cambrian.Generated.Host`. `lean.external_calls` states how
  that host may behave; the default `havoc_all` over-approximates reentrancy.
- **Layout** (under `<output_dir>/`): `lakefile.toml`, `lean-toolchain`,
  `Cambrian/Prelude.lean`, `Cambrian/Generated/<Entity>.lean`,
  `<Entity>Routes.lean`, `World.lean`, `<Entity>Spec.lean`, and when the program needs them
  `Host.lean` and `Pure.lean`.

Route entry-points take `(w : World) (inst : <E>.Identity) (ctx : MsgCtx) (args…)`
and return `World × T` (or `RouteResult` when the route can fail).

## Project YAML reference (excerpt)

| Block / field | Purpose |
|---------------|---------|
| `target: "evm" \| "lean"` | Backend selection. |
| `sources: [<path>, ...]` | `.cam` files merged into one program. |
| `library_paths: [<path>, ...]` | Optional search roots for library-tier files (`${VAR}` expanded). No default root. |
| `imports: [<path>, ...]` | Optional library-tier `.cam` files (F4). Yaml dir first, then `library_paths` (F5 on miss). Does not namespace. |
| `output_dir: <path>` | Generated artifacts (default `build/`). |
| `deterministic_addresses: bool` | Always on for `evm`; an explicit `false` there is **F6**. |
| `evm.allow_constructor_payable: bool` | When `false`, entity constructors omit `payable`, and factory entry points reject value (default `true`). |
| `evm.uups_entities: [Entity]`, `evm.erc1822_entities: [Entity]` | Deploy these entities behind an ERC-1967 proxy, upgradable with `evm::upgradeTo` (attested) or `evm::upgradeToAndCall` (ERC-1822). Needs `allow_constructor_payable: false`. Rules F9 / E32 / L21; see [Upgradeable entities (EVM)](../docs/LANGUAGE.md#upgradeable-entities-evm). |
| `evm.implementation_initial_state: [{entity, member, value, emit?}]` | Unsigned member values written by an upgradeable entity's implementation constructor only, never in proxy storage (**F9**). |
| `foundry.{solc_version, evm_version, optimizer, optimizer_runs, via_ir}` | Compiler settings written to `foundry.toml`. |
| `foundry.fuzz_runs` | Overrides `fuzz.runs` for Foundry. |
| `foundry.profiles.<name>.{fuzz_runs, invariant_runs, invariant_depth, fail_on_revert}` | Tuning for the generated `cambrian` and `cambrian_night` profiles. |
| `foundry.remappings: ["prefix=path", ...]` | Solidity remappings, passed through verbatim. |
| `fuzz.{runs, seed, max_local_rejects}` | Fuzz defaults (256 runs, seed 0 = not pinned, 1024 rejects). `fuzz.shrink` is accepted and has no effect (**F7**). |
| `invariant.{runs, depth, fail_on_revert, seed, max_local_rejects}` | Defaults shared by all `invariant` declarations (256 runs, depth 50, `false`, 0, 1024). |
| `lean.numerics: nat \| overflow-wrap \| overflow-panic` | Lean numeric model (default `nat`). |
| `lean.proof_helpers: bool` | When `false`, emit specs only, without the generated proof helpers and proof scripts (default `true`). |
| `lean.intrinsics: opaque \| executable` | EVM crypto intrinsics: abstract models with property axioms (default), or computable non-cryptographic stand-ins. |
| `lean.sha256: opaque \| concrete` | `evm::sha256`: an abstract host (default) or the computable FIPS 180-4 model. |
| `lean.external_calls.{default, raw_transfers, routes}` | How calls outside the program may behave: `havoc_all`, `havoc_others`, `nondet` or `unreachable`; `routes` maps `Entity.route` or `Entity._` to one of them (**F8**). |
| `lean.lean_toolchain: <toolchain>` | Toolchain written to the generated `lean-toolchain`. |

Unknown keys are reported (**F7**) and ignored; unknown `lean.*` values are errors (**F2**).

See [docs/LANGUAGE.md](../docs/LANGUAGE.md) for `test` / `fuzz` / `invariant`
syntax. Tests in `.cam` lower to Foundry (`forge test`) on EVM.

## Tests

```bash
cargo test --release -p cambrian-transpiler --no-fail-fast                # everything
cargo test --release -p cambrian-transpiler --test test_validate          # validation rules
cargo test --release -p cambrian-transpiler --test test_std               # `std::` parser and rules
cargo test --release -p cambrian-transpiler --test test_std_str_matrix    # `std::str` on Foundry and Lake
cargo test --release -p cambrian-transpiler --test test_codegen_evm       # Solidity codegen
cargo test --release -p cambrian-transpiler --test test_evm_forge_harness # generated Foundry harness
cargo test --release -p cambrian-transpiler --test test_codegen_lean      # Lean codegen
cargo test --release -p cambrian-transpiler --test test_codegen_lean_props --test test_codegen_lean_world
cargo test --release -p cambrian-transpiler --test test_lean_completeness --test test_lean_matrix

# Also run `lake build` on the generated projects
CAMBRIAN_TEST_LEAN_BUILD=1 cargo test --release -p cambrian-transpiler --test test_std_lean --test test_std_str_matrix
```

Policy: [docs/TESTING_TARGETS.md](../docs/TESTING_TARGETS.md).
`std::` spec: [docs/STDLIB.md](../docs/STDLIB.md).

Tests that need `forge` or `lake` skip when the tool is not on `PATH`.

## Dependencies

- **[LALRPOP](https://github.com/lalrpop/lalrpop)** — parser generator (build-time)
- **[sha2](https://crates.io/crates/sha2)** — hashing used by address / digest lowering
