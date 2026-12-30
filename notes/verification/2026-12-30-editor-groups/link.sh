#!/usr/bin/env bash
# Usage: bash link.sh TARGET_DIR LIBYU_CORE_RLIB PROGRAM
set -euo pipefail
root=$(cd "$(dirname "$0")" && pwd)
lib=$(realpath "$2")
output=$(realpath -m "$3")
cd "$1/release"
paths=()
for dir in build/*/*/out; do paths+=("-Ldependency=$dir"); done
rustc --edition=2024 -C opt-level=3 --extern yu_core="$lib" \
    --extern serde_json="$(find build -name 'libserde_json-*.rlib' -print -quit)" \
    --extern mimalloc="$(find build -name 'libmimalloc-*.rlib' -print -quit)" \
    "${paths[@]}" "$root/probe.rs" -o "$output"
