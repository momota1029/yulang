#!/usr/bin/env bash
set -euo pipefail
ulimit -s 65536
d=$(realpath "$1")
cd "$d/baseline"
# Include all tracked .yu sources (including negatives) and generated documents.
mapfile -d '' files < <(find . -type f -name '*.yu' -not -path './target/*' -print0 | LC_ALL=C sort -z)
files+=("$d/input/"*.yu "$d/input/"*/article.yu)
echo "${#files[@]} inputs"
for version in old new; do
    timeout 150 "$d/parse-$version" 0 "${files[@]}" >"$d/$version.cst"
done
cmp "$d/old.cst" "$d/new.cst"
wc -c "$d/new.cst"
