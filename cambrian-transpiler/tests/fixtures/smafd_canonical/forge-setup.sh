#!/usr/bin/env bash
# Copyright (C) 2025-2026 The Cambrian Authors
# SPDX-License-Identifier: GPL-3.0-only
# Run from `build/` after transpile: bash ../forge-setup.sh

set -euo pipefail

if [ ! -d "lib/forge-std" ]; then
    forge install foundry-rs/forge-std --no-git
fi

if [ -d "../script" ] && [ ! -d "script" ]; then
    cp -r ../script script
fi

cat <<'EOM'
Setup complete.

Run the default suite:
    forge test

Run with the tiered Cambrian profiles:
    FOUNDRY_PROFILE=cambrian       forge test    # cheap CI cycle
    FOUNDRY_PROFILE=cambrian_night forge test    # overnight stress
EOM
