# SMAFD PL-F-INV-04 fixture (Run #9 cp_004)

Minimal TokenCore project with explicit
`deploy { 0xd01 }` on the ctor-mint supplemental invariant.

| File | Role |
| --- | --- |
| `TokenCore.cam` | Entity (burn route); the constructor mints to its `initial_holder` argument |
| `TokenCore.properties.cam` | Catalog `INV-TCORE-001`…`004` + properties |
| `TokenCore.invariant.cam` | CP-001…CP-003 four-actor overlays |
| `TokenCore.invariant_ctor_mint.cam` | CP-004 with `deploy { 0xd01 }` |
| `project.lean.yaml` / `project.evm.yaml` | The same sources on Lean and Foundry |

The constructor takes the holder as an argument because the first `call constructor(..)`
runs before any `msg { sender }` (V81): a mint to `msg::sender` went to the default
sender, not to the `deployer` the properties name.

Gate: `cargo test -p cambrian-transpiler --test test_smafd_plf_inv04` (emit pins and the
properties on Foundry).

**W15** lint on ill-posed `totalSupply() == const` when `burn` is in the action pool.
