#!/bin/sh
# Standalone archives stay local. The Playground serves individual assets on demand.
set -eu
cd "$(dirname "$0")/../../.."
target=${CARGO_TARGET_DIR:-target}
dest="$target/yumark-preview"
example=article
features=syntax,pdf,yu-syntax/playground-stack
wizer=web/playground/node_modules/.bin/wizer
case "${1:-}" in
    --no-precompile) wizer= ;;
    --precompile) ;;
    --playground) dest="$target/playground-static/yumark" ;;
    --packages) example=packages; dest="$target/yumark-packages" ;;
    --steps) example=steps; dest="$target/yumark-steps" ;;
    "") if [ ! -x "$wizer" ]; then
        echo "Run npm ci --prefix web/playground to precompile the article. Building without it." >&2
        wizer=
    fi ;;
    *) echo "Usage: $0 [--precompile|--no-precompile|--packages|--steps|--playground]" >&2; exit 2 ;;
esac
if [ -n "$wizer" ]; then features="$features,preview-cache"; fi
mkdir -p "$dest"
YUMARK_PREVIEW_EXAMPLE="$example" cargo rustc --release --locked --target wasm32-unknown-unknown -p yu-core \
    --features "$features" --example yumark_preview -- \
    -C link-arg=-z -C link-arg=stack-size=16777216
wasm="$target/wasm32-unknown-unknown/release/examples/yumark_preview.wasm"
if [ -n "$wizer" ]; then
    # No WASI or JS imports during initialization. Generate a new snapshot
    # from this exact binary, before bindgen adds the JS object table.
    "$wizer" -f wizer.initialize -o "$wasm.prepared.wasm" "$wasm"
    wasm="$wasm.prepared.wasm"
fi
wasm-bindgen --target web --remove-name-section --out-dir "$dest" --out-name yumark_preview "$wasm"
# The local paper editor contains no typesetter, VM or fonts.
cargo build --release --locked --target wasm32-unknown-unknown -p yumark-editor-wasm
wasm-bindgen --target web --remove-name-section --out-dir "$dest" \
    "$target/wasm32-unknown-unknown/release/yumark_editor_wasm.wasm"
cp crates/yumark-editor/LICENSE-MIT "$dest/yumark-editor-LICENSE.txt"
# Vite copies the entire staging directory, including previous builds.
rm -f "$dest/STIXTwoMath-Regular.otf" "$dest/STIXTwoMath-OFL.txt"
for face in latinmodern-math HaranoAjiMincho-Regular HaranoAjiGothic-Medium; do
    if [ -n "${YUMARK_FONTS:-}" ]; then
        path="$YUMARK_FONTS/$face.otf"
    else
        path=$(kpsewhich "$face.otf") || { echo "Missing $face.otf" >&2; exit 1; }
    fi
    cp "$path" "$dest/$face.otf"
done
# Preserve the same five editor slots and archive format in the demos.
mkdir -p "$dest/en"
if [ "$example" != article ]; then
    for slot in introduction method conclusion experiment; do
        : > "$dest/$slot.yu"
        : > "$dest/en/$slot.yu"
    done
fi
cp examples/yumark_"$example"/*.yu web/playground/preview/* "$dest/"
cp examples/yumark_"$example"/en/*.yu "$dest/en/"
cp web/playground/fonts/LatinModernMath-LICENSE.txt web/playground/fonts/HaranoAji-LICENSE.txt "$dest/"
if [ "${1:-}" = --playground ]; then exit 0; fi
node web/playground/scripts/pack-preview.mjs "$dest"
printf "Open %s.html\n" "$dest"
printf 'python3 -m http.server 8765 --bind 127.0.0.1 --directory "%s"\n' "$dest"
