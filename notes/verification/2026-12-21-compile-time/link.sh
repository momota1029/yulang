#!/usr/bin/env bash
# From the checkout to measure, using a clean release target per revision.
set -euo pipefail
: "${OUT:?}" "${CARGO_TARGET_DIR:?}"
cd "$OUT/tree"
cargo build --locked --release -p yu-core --features syntax,pdf --bin yulang
lib="$CARGO_TARGET_DIR/release"
shopt -s nullglob
dirs=("$lib"/build/*/*/out)
if [[ -d "$lib/deps" ]]; then dirs+=("$lib/deps"); fi
args=()
for path in "${dirs[@]}"; do args+=(-L "dependency=$path"); done
for name in yu_core yu_syntax mimalloc rustybuzz krilla zip roxmltree serde_json serde sha2 png zune_jpeg biblatex yumark_editor unicode_segmentation unicode_width unicode_script hypher unicode_ident http; do
    files=()
    for path in "${dirs[@]}"; do files+=("$path"/lib"$name"-*.rlib); done
    args+=(--extern "$name=${files[0]}")
done
rustc --edition=2024 -O "$OUT/probe.rs" "${args[@]}" -o "$OUT/$1"
