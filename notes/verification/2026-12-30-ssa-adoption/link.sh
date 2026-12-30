#!/usr/bin/env bash
# Link against the locally built runtime and its exact dependencies.
set -euo pipefail
here=$(realpath "$(dirname "$0")")
root=$1
out=$2
shift 2
dirs=()
for dir in "$root"/build/*/*/out "$root/deps"; do
    if [[ -d $dir ]]; then dirs+=(-L "dependency=$dir"); fi
done
rustc --edition 2024 -O "$here/bench.rs" "${dirs[@]}" --extern "yu_core=$root/libyu_core.rlib" -o "$out" "$@"
