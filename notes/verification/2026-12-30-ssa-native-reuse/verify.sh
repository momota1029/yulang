#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off
ulimit -s 65536
here=$(realpath "$(dirname "$0")")
affine=$here/../2026-12-30-affine-handlers
d=$1
label=$2
bin=$3
flags=()
if [[ $label == new ]]; then flags=(--cfg candidate); fi
bash "$here/link.sh" "$bin" "$d/bench-$label" "${flags[@]}"
bash "$affine/link.sh" "$bin" "$d/paths-$label" --cfg trial
"$d/paths-$label" --check "$d/edges/"*.yu "$d/timed/"*.yu >"$d/paths-$label.tsv"
cmp "$affine/paths-jit.tsv" "$d/paths-$label.tsv"
bash "$affine/validate.sh" "$d" "$label" "$bin"
