# PoC EVA-13

**Type:** codegen / manual repro (parser cannot embed raw `"` in `.cam` string).

**Evidence:** `cambrian-transpiler/src/codegen/solidity/core/expr.rs` — `format!("\"{}\"", v)` without escape.

**Manual repro:** transpile any route returning a string literal containing `"` or `\` from a hex/const workaround; emitted Solidity breaks solc or mis-parses.

**Fix slice:** P3-B in fix plan.
