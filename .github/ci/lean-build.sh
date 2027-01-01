#!/usr/bin/env bash
# Copyright (C) 2025-2026 The Cambrian Authors
# SPDX-License-Identifier: GPL-3.0-only

# Tests that build the emitted Lean with lake. Their forge halves run in the
# other jobs and skip here.
. "$(dirname "$0")/common.sh"
require_rust
require_lake
export CAMBRIAN_TEST_P8_EXEC_GATE=1
set -x

cargo build -p cambrian-transpiler
cargo test -p cambrian-transpiler --test test_std_lean -- --nocapture
cargo test -p cambrian-transpiler --test test_codegen_lean -- lake_build_smoke
cargo test -p cambrian-transpiler --test test_codegen_lean_props -- lake_build_smoke
cargo test -p cambrian-transpiler --test test_codegen_lean_world -- lake_build_smoke
cargo test -p cambrian-transpiler --test test_lean_matrix -- lake_builds
cargo test -p cambrian-transpiler --test test_lean_event_throw_continuation event_throw_continuation_lake_build -- --nocapture
cargo test -p cambrian-transpiler --test test_deployment_authority deployment_authority_lean_lemmas_check -- --nocapture
cargo test -p cambrian-transpiler --test test_deployment_constructor_parity nested_deploy_lean_executes_constructor -- --nocapture
cargo test -p cambrian-transpiler --test test_explicit_invariant_construction explicit_setup_lean_builds_and_rejection_is_proved -- --nocapture
cargo test -p cambrian-transpiler --test test_hardening_port_fixes lake_build -- --nocapture
cargo test -p cambrian-transpiler --test test_audit_validator audit_val_003 -- --nocapture
cargo test -p cambrian-transpiler --test test_audit_validator audit_val_003b_l8 -- --nocapture
cargo test -p cambrian-transpiler --test test_audit_validator audit_val_003b_l9 -- --nocapture
cargo test -p cambrian-transpiler --test test_audit_validator audit_val_003b_l10 -- --nocapture
cargo test -p cambrian-transpiler --test test_audit_validator audit_val_003b_l12 -- --nocapture
cargo test -p cambrian-transpiler --test test_audit_lean audit_lean_t_lean_010 -- --nocapture
cargo test -p cambrian-transpiler --test test_audit_lean audit_lean_h4 -- --nocapture
cargo test -p cambrian-transpiler --test test_audit_lean_expr audit_lean_expr_matrix_lake_build -- --nocapture
cargo test -p cambrian-transpiler --test test_audit_differential -- --nocapture
cargo test -p cambrian-transpiler --test test_audit_lean_specs -- --nocapture
# Env-gated lake legs (CAMBRIAN_TEST_LEAN_BUILD / P8 exec gate).
cargo test -p cambrian-transpiler --test test_audit_phase_m -- --nocapture
cargo test -p cambrian-transpiler --test test_domain_fixture_exec -- --nocapture
# Book-audit Lean pins; the forge legs self-skip in this job.
cargo test -p cambrian-transpiler --test test_book_audit_fixes -- --nocapture
# Lean halves of the Foundry / Lean agreement regressions.
cargo test -p cambrian-transpiler --test test_audit_report_1225 -- --nocapture
