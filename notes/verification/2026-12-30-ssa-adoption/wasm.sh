#!/usr/bin/env bash
# Arguments: Cargo target directory and a folder containing compare/.
set -euo pipefail
here=$(realpath "$(dirname "$0")")
target=$1
d=$2
root="$target/wasm32-unknown-unknown/release"
dirs=()
for dir in "$root"/build/*/*/out "$root/deps" "$target"/release/build/*/*/out "$target/release/deps"; do
    if [[ -d $dir ]]; then dirs+=(-L "dependency=$dir"); fi
done
shopt -s nullglob
for lib in wasm_bindgen yu_core; do
    candidates=("$root"/build/*/*/out/lib"$lib"-*.rlib "$root"/deps/lib"$lib"-*.rlib)
    test "${#candidates[@]}" -eq 1
    dirs+=(--extern "$lib=${candidates[0]}")
done
export CARGO_PKG_NAME=check CARGO_PKG_VERSION=0.1.0 CARGO_MANIFEST_DIR="$here"
rustc --edition 2024 --target wasm32-unknown-unknown --crate-type cdylib -O \
    -C link-arg=-z -C link-arg=stack-size=16777216 "$here/wasm.rs" "${dirs[@]}" -o "$d/check.wasm"
wasm-bindgen --target nodejs --out-dir "$d/wasm" "$d/check.wasm"
wasm-bindgen --target nodejs --out-dir "$d/wasm" "$root/yu_playground.wasm"
node "$here/play.cjs" "$d"
