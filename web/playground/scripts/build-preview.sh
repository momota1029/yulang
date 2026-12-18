#!/bin/sh
# Build a separate local directory. Nothing here is copied into the Pages bundle.
set -eu
cd "$(dirname "$0")/../../.."
target=${CARGO_TARGET_DIR:-target}
dest="$target/yumark-preview"
mkdir -p "$dest"
cargo rustc --release --locked --target wasm32-unknown-unknown -p yu-core \
    --features syntax,pdf,yu-syntax/playground-stack --example yumark_preview -- \
    -C link-arg=-z -C link-arg=stack-size=16777216
wasm-bindgen --target web --remove-name-section --out-dir "$dest" \
    "$target/wasm32-unknown-unknown/release/examples/yumark_preview.wasm"
for face in STIXTwoMath-Regular HaranoAjiMincho-Regular HaranoAjiGothic-Medium; do
    path=$(kpsewhich "$face.otf") || { echo "Missing $face.otf" >&2; exit 1; }
    cp "$path" "$dest/$face.otf"
done
cp examples/yumark_article/*.yu web/playground/preview/* "$dest/"
node web/playground/scripts/pack-preview.mjs "$dest"
printf "Open %s.html\n" "$dest"
printf 'python3 -m http.server 8765 --bind 127.0.0.1 --directory "%s"\n' "$dest"
