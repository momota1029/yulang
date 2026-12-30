#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off
ulimit -s 65536
here=$(realpath "$(dirname "$0")")
affine=$here/../2026-12-30-affine-handlers
d=$1
label=$2
mode=$3
bin=$4
flags=()
if [[ $label == new ]]; then flags=(--cfg candidate); fi
bash "$here/link.sh" "$bin" "$d/bench-$label-$mode" "${flags[@]}"
if [[ $label == new ]]; then
    bash "$affine/link.sh" "$bin" "$d/paths-$mode" --cfg trial
    "$d/paths-$mode" --check "$d/edges/"*.yu "$d/timed/"*.yu >"$d/paths-$mode.tsv"
    cmp "$affine/paths-$mode.tsv" "$d/paths-$mode.tsv"
    bash "$affine/validate.sh" "$d" "$mode" "$bin"
elif [[ $mode == jit ]]; then
    bash "$affine/validate.sh" "$d" base "$bin"
fi
