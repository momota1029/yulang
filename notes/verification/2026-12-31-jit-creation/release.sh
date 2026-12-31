#!/usr/bin/env bash
# Link the existing integration suite to the exact release library being measured.
set -euo pipefail
root=$1
out=$2
shopt -s nullglob
args=()
for dir in "$root"/build/*/*/out "$root/deps"; do
    if [[ -d $dir ]]; then args+=(-L "dependency=$dir"); fi
done
libs=("$root"/build/tempfile/*/out/libtempfile-*.rlib "$root"/deps/libtempfile-*.rlib)
test "${#libs[@]}" -eq 1
export CARGO_MANIFEST_DIR=$PWD/crates/yu-core
rustc --edition 2024 --test crates/yu-core/tests/cps_runtime.rs \
    --cfg 'feature="jit"' --cfg 'feature="pdf"' --cfg 'feature="syntax"' \
    "${args[@]}" --extern "yu_core=$root/libyu_core.rlib" \
    --extern "tempfile=${libs[0]}" -o "$out"
(cd "$CARGO_MANIFEST_DIR" && "$out" --test-threads=2)
