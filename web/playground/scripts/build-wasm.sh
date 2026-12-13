#!/bin/sh
set -eu
cd "$(dirname "$0")/../../.."
cargo rustc -p yu-playground --target wasm32-unknown-unknown --lib --release --locked -- \
    -C link-arg=-z -C link-arg=stack-size=16777216
wasm-bindgen --target web --out-dir web/playground/src/wasm \
    "${CARGO_TARGET_DIR:-target}/wasm32-unknown-unknown/release/yu_playground.wasm"
