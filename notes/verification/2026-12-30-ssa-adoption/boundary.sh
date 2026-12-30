#!/usr/bin/env bash
set -euo pipefail
ulimit -s 65536
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off
here=$(realpath "$(dirname "$0")")
d=$1
mode=$2
bin=$3
bash "$here/../2026-12-29-word-counts/link.sh" "$here/boundary.rs" "$bin" "$d/boundary-$mode"
for src in "$d/boundary/"*.yu; do
    "$d/boundary-$mode" "$mode" "$src"
done >"$d/boundary-$mode.tsv"
wc -l "$d/boundary-$mode.tsv"
