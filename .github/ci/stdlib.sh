#!/usr/bin/env bash
# Copyright (C) 2025-2026 The Cambrian Authors
# SPDX-License-Identifier: GPL-3.0-only

# Shipped token and vault suites: forge, ABI, mutants, lake.
. "$(dirname "$0")/common.sh"
require_rust
require_forge
require_lake
export CAMBRIAN_TEST_STDLIB=1
set -x

cargo test -p cambrian-transpiler --test test_audit_stdlib -- --nocapture --test-threads=1
