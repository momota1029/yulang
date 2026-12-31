#!/usr/bin/env bash
# Compare two controls with the same 17th-run counters as offset/shared.
set -euo pipefail
here=$(realpath "$(dirname "$0")")
d=$(realpath "$1")
out=$(realpath "$2")
cpu=$3
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off
tmp=$(mktemp -d "$d/controls.XXXXXXXX")
mkdir "$tmp/cases"
cp "$d/reentry/cases"/four.{yu,out} "$tmp/cases/"
cp "$d/control/concat.yu" "$tmp/cases/"
python3 -B -c 'print(sum(len(str(i))+1 for i in range(3000)))' >"$tmp/cases/concat.out"
sed -e 's/offset/concat/g' -e 's/shared/four/g' -e 's/small-/control-/' \
    "$here/../2026-12-31-dense-requests/short.sh" >"$tmp/count.sh"
for v in base jit; do
    ln -s "$d/run-$v" "$tmp/run-$v"
    bash "$tmp/count.sh" "$tmp" "$out" "$cpu" "$v"
    "$d/hot-$v" "$tmp/cases/"*.yu >"$out/control-hot-$v.tsv"
    cat "$out/control-$v.tsv" "$out/control-hot-$v.tsv"
done
