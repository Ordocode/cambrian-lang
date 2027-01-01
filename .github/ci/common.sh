# Copyright (C) 2025-2026 The Cambrian Authors
# SPDX-License-Identifier: GPL-3.0-only

# Sourced by the job scripts in this directory. Each script holds the commands
# and settings of one CI job; every CI system only installs the tools and calls
# it, so a job cannot differ from one system to another. The checks below stop
# a job that would run with other tool versions than the pinned ones.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/../.."
. .github/ci/versions.env

require_version() { # <tool> <expected> <found>
  if [[ "$3" != "$2" ]]; then
    echo "$1: expected version $2, found ${3:-none}" >&2
    exit 1
  fi
  echo "$1 $3"
}

require_rust() {
  local want
  want="$(sed -n 's/^channel *= *"\(.*\)"/\1/p' rust-toolchain.toml)"
  require_version rustc "$want" "$(rustc --version | awk '{print $2}')"
  # Fails when Cargo.lock does not match the manifests.
  cargo metadata --locked --format-version 1 >/dev/null
}

require_forge() {
  local found
  found="$(forge --version 2>/dev/null | sed -n '1s/^forge Version: //p' || true)"
  require_version forge "$FOUNDRY_VERSION" "${found%%-*}"
  # A forge test without forge fails instead of skipping.
  export CAMBRIAN_REQUIRE_FORGE=1
}

require_lake() {
  local found
  found="$(lake --version 2>/dev/null | sed -n 's/.*(Lean version \(.*\))/\1/p' || true)"
  require_version lean "${LEAN_TOOLCHAIN##*:v}" "$found"
  export CAMBRIAN_TEST_LEAN_BUILD=1
}
