#!/usr/bin/env bash
# Run after the adoption suite's verify.sh for the same build.
set -euo pipefail
ulimit -s 65536
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off
here=$(realpath "$(dirname "$0")")
prior=$here/../2026-12-30-ssa-adoption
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
bash "$prior/link.sh" "$bin" "$d/measure-$tag" --cfg measured
bash "$here/../2026-12-29-word-counts/link.sh" "$prior/coverage.rs" "$bin" "$d/check-$tag"
"$d/check-$tag" "$d/cases/"*.yu >"$d/coverage-$tag.tsv"
"$d/verify-$key/check-$key" "$d/small/"*.yu >"$d/small-$tag.tsv"
"$d/verify-$key/depth-$key" "$d/small/"*.yu >"$d/depth-$tag.tsv"
cmp <(cut -f1,7 "$d/small-base-plain.tsv") <(cut -f1,7 "$d/small-$tag.tsv")
cmp "$d/depth-base-plain.tsv" "$d/depth-$tag.tsv"
for f in "$d"/{cases,small}/*.yu; do
    "$bin/yuami" run --depth 65536 "$f" | cmp - "${f%.yu}.out"
done
