#!/usr/bin/env bash
# Copyright (C) 2025-2026 The Cambrian Authors
# SPDX-License-Identifier: GPL-3.0-only

# Forge oracle subset of the coverage suites.
. "$(dirname "$0")/common.sh"
require_rust
require_forge
export CAMBRIAN_TEST_COVERAGE_FORGE=1
set -x

cargo build -p cambrian-transpiler
cargo test -p cambrian-transpiler --test test_audit_coverage_validate -- --nocapture
cargo test -p cambrian-transpiler --test test_audit_coverage_ir -- --nocapture
cargo test -p cambrian-transpiler --test test_audit_coverage_analysis -- --nocapture
cargo test -p cambrian-transpiler --test test_audit_coverage_codegen pw3_o009 -- --nocapture
cargo test -p cambrian-transpiler --test test_audit_phase_n pw3_o009 -- --nocapture
