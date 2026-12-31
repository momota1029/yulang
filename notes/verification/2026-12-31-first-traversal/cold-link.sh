#!/usr/bin/env bash
# Same release artifacts and allocator as 2026-12-30-map-and-text/link.sh.
set -euo pipefail
here=$(realpath "$(dirname "$0")")
root=$1
out=$2
shopt -s nullglob
args=()
for dir in "$root"/build/*/*/out "$root/deps"; do
    if [[ -d "$dir" ]]; then args+=(-L "dependency=$dir"); fi
done
for name in libc mimalloc; do
    hits=("$root"/build/*/*/out/lib"$name"-*.rlib "$root"/deps/lib"$name"-*.rlib)
    if [[ $name == mimalloc && -n ${MIMALLOC:-} ]]; then hits=("$MIMALLOC"); fi
    [[ ${#hits[@]} == 1 ]]
    args+=(--extern "$name=${hits[0]}")
done
rustc --edition 2024 -O "$here/cold.rs" "${args[@]}" --extern "yu_core=$root/libyu_core.rlib" -o "$out"
