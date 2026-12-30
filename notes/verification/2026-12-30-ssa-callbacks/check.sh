#!/usr/bin/env bash
# After verify.sh and the sequence tests.
set -euo pipefail
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off
ulimit -s 65536
d=$1
label=$2
mode=$3
bin=$4
key=$mode
if [[ $label == base ]]; then
    key=base
    if [[ $mode == jit ]]; then key=before; fi
fi
tag=$label-$mode
"$d/verify-$key/check-$key" "$d/extra/compare/"*.yu >"$d/callback-$tag.tsv"
"$d/verify-$key/depth-$key" "$d/extra/compare/"*.yu >"$d/callback-depth-$tag.tsv"
cmp <(cut -f1,7 "$d/callback-base-plain.tsv") <(cut -f1,7 "$d/callback-$tag.tsv")
cmp "$d/callback-depth-base-plain.tsv" "$d/callback-depth-$tag.tsv"
"$d/check-$tag" "$d/targets/"*.yu >"$d/large-$tag.tsv"
for f in "$d"/{targets,extra/compare}/*.yu; do
    "$bin/yuami" run --depth 65536 "$f" | cmp - "${f%.yu}.out"
done
