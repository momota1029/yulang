#!/usr/bin/env bash
# Run only after copying the headerless binaries and recording their address data.
set -euo pipefail
d=$(realpath "$1")
root=$d/$2
export CARGO_TARGET_DIR=$root/target
export YUAMI_STANDARD_HEADERS=$root/standard.headers
export CARGO_BUILD_JOBS=6
(cd "$3" && bash scripts/release/build-checked.sh --lib)
test -s "$YUAMI_STANDARD_HEADERS"
cp "$root/target/release/yuami" "$root/yuami-checked"
