#!/usr/bin/env bash
set -euo pipefail
export YUAMI_CACHE=off YULANG_CACHE=off LC_ALL=C
ulimit -s 65536
here=$(realpath "$(dirname "$0")")
prior=$here/../2026-12-30-architecture-trials
d=$1
label=$2
bin=$3
out="$d/verify-$label"
bash "$prior/validate.sh" "$d/pre/all" "$out" "$label=$bin"
files=("$d/edges/"*.yu "$d/previous/"*_{32,2048}.yu "$d/cuts/"*.yu)
"$out/check-$label" "${files[@]}" >"$d/check-$label.tsv"
cmp <(cut -f1,7 "$d/check-base.tsv") <(cut -f1,7 "$d/check-$label.tsv")
"$out/depth-$label" "${files[@]}" "$d/timed/"*.yu >"$d/depth-$label.tsv"
cmp "$d/depth-base.tsv" "$d/depth-$label.tsv"
wc -l "$out/"*.tsv "$d/check-$label.tsv" "$d/depth-$label.tsv"
