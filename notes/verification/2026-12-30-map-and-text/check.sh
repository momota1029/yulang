#!/usr/bin/env bash
# Run base first. Check values, effects, depth errors and the CLI selection.
set -euo pipefail
ulimit -s 65536
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off
d=$(realpath "$1")
key=$2
bin=$(realpath "$3")
prefix=notes/verification/2026-12-30
link=notes/verification/2026-12-29-word-counts/link.sh
bash "$link" "$prefix-indexed-sums/check.rs" "$bin" "$d/check-$key"
bash "$link" "$prefix-everyday-integration/depth.rs" "$bin" "$d/depth-$key"
"$d/check-$key" "$d/compare/"*.yu "$d/cases/"*.yu >"$d/result-$key.tsv"
"$d/depth-$key" "$d/compare/"*.yu >"$d/depth-$key.tsv"
cmp <(cut -f1,7 "$d/result-base.tsv") <(cut -f1,7 "$d/result-$key.tsv")
cmp "$d/depth-base.tsv" "$d/depth-$key.tsv"
for file in "$d"/{compare,cases}/*.out; do
    "$bin/yuami" run --depth 65536 "${file%.out}.yu" | cmp - "$file"
done
