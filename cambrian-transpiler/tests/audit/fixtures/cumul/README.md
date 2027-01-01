# Cumulative audit PoC fixtures

Minimal reproducers collected by the cumulative EVM + Lean audit.

Harness: `cargo test --release -p cambrian-transpiler --test test_audit_cumulative_poc`

**Convention:** PoC tests **PASS** while the bug is still present. After a fix slice lands, flip the test to desired-semantics (Forge/inspect PASS = fixed).

## Layout

| Pattern | Meaning |
| --- | --- |
| `cumul_<id>_*.cam` + `.yaml` | Minimal reproducer |
| `NOTES/<ID>.md` | Static / refuted / doc-only evidence |
| `../forge/Cumul*.t.sol` | Forge exec PoC (EVM) |

## Forge exec PoCs

| ID | Fixture | Forge test |
| --- | --- | --- |
| EVA-01 | `cumul_eva01_private_route` | `CumulEva01Private.t.sol` |
| EVA-02 | `cumul_eva02_receive_from` | `CumulEva02ReceiveFrom.t.sol` |
| EVA-03 | `cumul_eva03_phased_ctor_empty` | `CumulEva03PhasedCtor.t.sol` |
| EVA-04 | `cumul_eva04_init_nested_deploy` | `CumulEva04NestedDeploy.t.sol` |
| EVA-06 | `cumul_eva06_member_default_order` | `CumulEva06DefaultOrder.t.sol` |
| EVA2-01 | `cumul_eva2_01_option_unwrap` | `CumulEva2_01Unwrap.t.sol` |

## Codegen inspect PoCs (in harness)

See `test_audit_cumulative_poc.rs` — `poc_*` tests for emission pins and Lean routes scans.

## NOTE-only rows

See `NOTES/` for EVA-11..15, EVA2-11..15, LEAN-* refuted/intended/doc rows.
