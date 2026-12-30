#!/usr/bin/env bash
# Native build. The compiler must run on the build machine. Use the
# target's own features and profile in both stages, including on Windows.
set -euo pipefail
cd "$(dirname "$0")/../.."

# Allow the release job to keep the same input for the extension build.
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
headers=${YUAMI_STANDARD_HEADERS:-"$scratch/standard.headers"}
if command -v cygpath >/dev/null; then
  headers=$(cygpath -m "$headers")
fi
unset YUAMI_STANDARD_HEADERS
args=(--locked --profile "${YUAMI_BUILD_PROFILE:-release}" -p yu-core --features yu-core/syntax,yu-core/pdf)
cargo run "${args[@]}" --example standard_headers -- "$headers"
YUAMI_STANDARD_HEADERS="$headers" cargo build "${args[@]}" --bin yuami "$@"
