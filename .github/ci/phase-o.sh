#!/usr/bin/env bash
# Copyright (C) 2025-2026 The Cambrian Authors
# SPDX-License-Identifier: GPL-3.0-only

# Wave-3 matrices with lake and forge. Goes on after a failing binary so that
# later matrices still run.
. "$(dirname "$0")/common.sh"
require_rust
require_forge
require_lake
set -x

cargo build -p cambrian-transpiler
set +e
status=0
run() {
  cargo test --no-fail-fast -p cambrian-transpiler --test "$1" ${2:+"$2"} -- --nocapture --test-threads=1 || status=1
}
run test_audit_layout_matrix
run test_audit_arith_matrix
run test_audit_deploy_matrix pw3_g002
run test_audit_type_fuzz
run test_audit_stdlib_matrix
run test_audit_p7_admit_matrix
run test_audit_dispatch_matrix
run test_audit_scaling_matrix
run test_audit_invariant_matrix
run test_audit_iter_matrix
cargo test --no-fail-fast -p cambrian-transpiler --test test_audit_differential -- --nocapture --test-threads=1 || status=1
cargo test --no-fail-fast -p cambrian-transpiler --test test_audit_fuzz audit_fuzz_iterator -- --nocapture || status=1
exit $status
