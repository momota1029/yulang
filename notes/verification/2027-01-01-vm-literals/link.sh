#!/usr/bin/env bash
set -euo pipefail
here=$(dirname "$0")
lib=$(realpath "$1")
shopt -s nullglob
dirs=("$lib"/build/*/*/out)
if [[ -d "$lib/deps" ]]; then dirs+=("$lib/deps"); fi
args=()
for path in "${dirs[@]}"; do args+=(-L "dependency=$path"); done
for name in yu_core yu_syntax mimalloc rustybuzz krilla zip roxmltree serde_json serde sha2 png zune_jpeg biblatex yumark_editor unicode_segmentation unicode_width unicode_script hypher unicode_ident http qrcodegen num_bigint hayro unicode_normalization; do
    files=()
    for path in "${dirs[@]}"; do files+=("$path"/lib"$name"-*.rlib); done
    test "${#files[@]}" -gt 0
    args+=(--extern "$name=${files[0]}")
done
rustc --edition=2024 -O "$here/worker.rs" "${args[@]}" -o "$2"
