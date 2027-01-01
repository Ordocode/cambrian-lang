# SMAFD canonical Cambrian project (RehearsalToken + RhtRegistry)

**Status:** canonical showcase for SMAFD / dual-target workflow (Run #13 @ 2026-09-25).

Copy the parametric fuzz and integration patterns from here, not empty `property () for` shells.
Regression pin: `test_smafd_run13_regression_matrix`.

Reference layout for the SMAFD dual-target workflow: **two entities**, a **catalog** of
`property` / `invariant` specs, supplemental overlays, and standalone integration tests —
all listed in `project.yaml` `sources` (no parity clones, no duplicate Foundry-only `.cam`
files). Factory deploy via `CambrianFactory` is mandatory on EVM (`deterministic_addresses:
true` default).

## Directory layout

```
smafd_canonical/
  cambrian-contracts/
    RehearsalToken.cam              # primary entity (ERC-20 rehearsal)
    RhtRegistry.cam                 # companion entity (immutable token pointer)
    RehearsalToken.test.cam         # unit tests
    RehearsalToken.integration.test.cam   # standalone integration tests (CTI comment)
    RehearsalToken.fuzz.cam         # supplemental property delta (CP-001)
    RehearsalToken.multi.fuzz.cam   # Lean supplemental cross-entity fuzz (CP-M02; not on EVM yaml)
    RehearsalToken.invariant.cam    # #[instantiates] INV-RHT-001 + init delta
    RehearsalToken.invariant_ctor_mint.cam
    RehearsalToken.multi.invariant.cam    # multi-entity invariant INV-RHT-M01
  docs/cambrian-spec/
    RehearsalToken.properties.cam         # single-entity catalog
    RehearsalToken.multi.properties.cam   # cross-entity catalog (EVM + Lean sources)
  script/
    DeployRehearsalToken.s.sol      # hand Foundry deploy script (U6-doc; not codegen)
  project.evm.yaml                  # Foundry leg (11 sources)
  project.lean.yaml                 # Lean leg (11 sources)
```

## Capability matrix

| Capability | EVM (`project.evm.yaml`) | Lean (`project.lean.yaml`) |
| --- | --- | --- |
| Multiple entities | `RehearsalToken` + `RhtRegistry` | same |
| Factory-only deploy | `CambrianFactory.deploy*` in setUp / invariant harness | CREATE2 model in `World` |
| Plain `test` | `RehearsalToken.test.cam` | same |
| Integration `test` | `RehearsalToken.integration.test.cam` (9 theorems) | same |
| Catalog `property` | `RehearsalToken.properties.cam` → `test` / `testFuzz` | same → `theorem prop_rht_*` |
| `#[instantiates]` fuzz delta | `RehearsalToken.fuzz.cam` | + `RehearsalToken.multi.fuzz.cam` |
| Single-entity invariant | CP-001 / CP-002 overlays | same |
| Multi-entity invariant | `RehearsalToken.multi.invariant.cam` (handler-first) | same → `inv_rht_m01_*` |
| Cross-entity `property` | `RehearsalToken.multi.properties.cam` (U8 prank sandwich deploy) | same |

### EVM cross-entity catalog (Run #13 Phase 6 / U8)

Cross-entity properties (`PROP-RHT-M01`…`M03`) use `msg { sender }` for `call` steps and
`deploy reg = RhtRegistry(...)` for factory deploy. The Foundry harness emits a **prank
sandwich** around each `deploy peer = Entity(...)` (`vm.stopPrank` → factory deploy →
`vm.startPrank(sender)`), so factory auth stays on the test contract while route calls
see the catalog sender (Q12-A).

## Required SMAFD elements (this fixture)

| Element | File | Notes |
| --- | --- | --- |
| Entity impl | `RehearsalToken.cam`, `RhtRegistry.cam` | Single source of truth per entity |
| Property catalog | `RehearsalToken.properties.cam` | Single-entity `property` + superseded `INV-RHT-001` |
| Cross-entity catalog | `RehearsalToken.multi.properties.cam` | EVM + Lean `sources` |
| Unit tests | `RehearsalToken.test.cam` | Plain `test` blocks |
| Integration tests | `RehearsalToken.integration.test.cam` | Standalone `test` + `// CTI: PROP-…` |
| Supplemental fuzz | `RehearsalToken.fuzz.cam`, `RehearsalToken.multi.fuzz.cam` | `#[instantiates]` + `assume` delta |
| Supplemental invariant | `RehearsalToken.invariant*.cam`, `multi.invariant.cam` | CP-* + INV-RHT-M01 |
| EVM-only platform tests | `RehearsalToken.evm.test.cam` | `90001` factory guard, `90004` re-init, deploy+expect |
| EVM project | `project.evm.yaml` | 11 `.cam` files |
| Lean project | `project.lean.yaml` | 11 `.cam` files; `lean.numerics: nat` |

## Copy this project (checklist)

1. Copy `smafd_canonical/` layout: entities, `docs/cambrian-spec/*.properties.cam`, overlays, `project.evm.yaml` / `project.lean.yaml`.
2. Transpile with **release** `cambrian-transpiler` (`deterministic_addresses: true` on EVM).
3. `cd build && bash setup.sh` then `forge test` (catalog + unit + EVM-only tests).
4. Optional: `forge script` after `setup.sh` copies `script/` (see below).
5. Repo gate: `cargo test --release -p cambrian-transpiler --test test_smafd_canonical_fixture` and Run #13 matrix R1.

## Canonical spec step order

Per `docs/LANGUAGE.md`, set the message context **before** `call constructor`:

```cam
msg { sender: deployer }
call constructor(deployer)
```

Do **not** rely on `call constructor` before `msg { sender }` (W11 anti-pattern).

Multi-entity properties follow the same order, then `deploy reg = …` after the token
constructor succeeds (EVM harness uses prank sandwich around peer deploy).

### V73 — do not pair `deploy` with `call peer.constructor`

After `deploy reg = RhtRegistry(...)`, the factory already ran `initialize`. A follow-up
`call reg.constructor(...)` is a **validator error (V73)** — use route calls (`call reg.tokenAddr()`)
or catalog `deploy` + `expect return` on the next step (see `RehearsalToken.evm.test.cam`).

## Reproduce (EVM / Foundry)

From this directory:

```bash
../../../../target/release/cambrian-transpiler --project project.evm.yaml
cp -r script build/script
cd build
bash ../forge-setup.sh    # forge-std + copy script/ for deploy rehearsal
forge test       # full catalog + integration + invariants (property harness)
```

### Deploy script vs `forge test`

| Surface | Purpose | Gate |
| --- | --- | --- |
| **`forge test`** (generated `test/*.t.sol`) | Catalog `property` / `invariant` / `test` / `fuzz` from `.cam` `sources` | `test_smafd_canonical_fixture` (`smafd_canonical_forge_all_green`) |
| **`forge script`** (`script/DeployRehearsalToken.s.sol`) | Operator rehearsal: broadcast factory + `deployRehearsalToken` on Sepolia | Hand-maintained; compile/run locally after copy into `build/` |

The deploy script does **not** replace property tests: it only exercises CREATE2 factory
deploy with the same `INITIAL_HOLDER` pin as harness `setUp`. Wrong chain reverts with
`"Sepolia only"`. Factory auth for catalog semantics (`platform::FactoryUnauthorized` /
`throw(90001)`) stays covered by `RehearsalToken.evm.test.cam` in the **`forge test`** suite.

Example (Sepolia RPC + funded `PRIVATE_KEY`):

```bash
forge script script/DeployRehearsalToken.s.sol:DeployRehearsalToken \
  --rpc-url "$SEPOLIA_RPC_URL" --broadcast -vvvv
```

Dry-run on a local node must use chain id `11155111` or the script reverts by design.

Regression gate:

```bash
cargo test --release -p cambrian-transpiler --test test_smafd_canonical_fixture
# 6/6 PASS
```

`setUp` deploys via **`CambrianFactory.deploy*`** (U4-4; EVM det mandatory per U4-6).
Multi-entity invariants use handler-first harness (U4-4c: `Handler` + `cam_wire`).
Constructor args pinned in `setUp` are hoisted; a body's first `call constructor(holder)`
(optionally under `msg { sender: holder }`) with the hoisted args and no
`expect throw` / `expect return` / `expect effects` on that call is elided in generated
Solidity — its `expect state` / predicates still run. `expect throw
platform::FactoryUnauthorized` emits `deploy*` under the current prank;
`platform::AlreadyInitialized` on a second init call emits a factory-pranked
`initialize()`. Forge pins the exact count (45 = 41 unit + 4 invariant).

Catalog `INV-RHT-001` is **superseded** by merged CP-* overlays (no third single-entity
invariant harness for the catalog row).

## Reproduce (Lean)

```bash
../../../../target/release/cambrian-transpiler --project project.lean.yaml
cd build-lean && lake build
```

Theorem slug snapshot:

```bash
cargo test --release -p cambrian-transpiler --test test_smafd_lean_canonical smafd_lean_canonical_theorem_slug_snapshot
```

**41** theorem slugs in `RehearsalTokenSpec.lean` (includes **9** `integration_*`, **3**
cross-entity `prop_rht_m*`, **1** multi-entity `inv_rht_m01_*`).

Optional lake smoke (opt-in):

```bash
CAMBRIAN_TEST_LEAN_BUILD=1 cargo test --release -p cambrian-transpiler --test test_smafd_lean_canonical smafd_lean_canonical_lake_build_smoke -- --ignored --nocapture
```

## What we intentionally omit

- `*.parity.fuzz.cam` / duplicate catalog clones for gates only
- `// @covers` comments — replaced by `#[instantiates]` (CAM-H-02)
- Full `call` / `expect` bodies under `#[instantiates]` on `test` (T37 / W2-BC-10)
- U6-D transpiler codegen for deploy scripts (hand `script/` only until backlog)

Catalog `property` / `invariant` bodies may reference entity `const` names
(`INITIAL_SUPPLY`, `ZERO`); the Foundry harness mirrors them as `private constant`
declarations at the top of each generated test contract.

## Lean platform throws (dual-target note)

EVM factory paths emit `platform::FactoryUnauthorized` / `AlreadyInitialized` as
`throw(90001)` / `throw(90004)` (see `RehearsalToken.evm.test.cam`). Lean parity for
some platform codes is still documented per-row in [`docs/EVM_GAPS.md`](../../../../docs/EVM_GAPS.md)
(e.g. `90004` on Lean init-route duplicate — gap vs EVM).

## Further reading

- [`docs/LANGUAGE.md`](../../../../docs/LANGUAGE.md) — catalog links, factory deploy, invariants
