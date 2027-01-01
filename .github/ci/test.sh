#!/usr/bin/env bash
# Copyright (C) 2025-2026 The Cambrian Authors
# SPDX-License-Identifier: GPL-3.0-only

# Workspace check, cambrian-core, and the whole transpiler suite with forge.
. "$(dirname "$0")/common.sh"
require_rust
require_forge
set -x

cargo check --workspace
cargo test -p cambrian-core
cargo build -p cambrian-transpiler
cargo test -p cambrian-transpiler --no-fail-fast
