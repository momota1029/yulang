#!/usr/bin/env bash
set -euo pipefail
ulimit -s 65536
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off PYTHONDONTWRITEBYTECODE=1
here=$(realpath "$(dirname "$0")")
prev=$here/../2027-01-01-rig-actions
d=$(realpath "$1")
if [[ $2 == prepare ]]; then
    bash "$prev/check.sh" "$d" prepare
    python3 -B "$here/inputs.py" "$d/finite"
    python3 -B "$here/two.py" "$d/two"
    exit
fi
out=$(realpath "$2")
mkdir "$d/rig-check"
bash "$prev/check.sh" "$d" "$d/rig-check"
cmp "$d/rig-check/check.tsv" "$prev/check.tsv"
for v in before after latest normal; do
    r=$d/$v
    "$r/probe" "$d/two/"*.yu >"$r/two.tsv"
    test "$(wc -l <"$r/two.tsv")" = 257
    cmp "$d/before/two.tsv" "$r/two.tsv"
    "$r/probe" "$d/finite/"*.yu >"$r/finite.tsv"
    test "$(wc -l <"$r/finite.tsv")" = 101
    cmp "$d/before/finite.tsv" "$r/finite.tsv"
    "$r/check" "$d/finite/"*.yu >"$r/finite-depth.tsv"
    test "$(wc -l <"$r/finite-depth.tsv")" = 500
    cat "$r/rig.tsv" "$r/finite-depth.tsv" >"$r/all-check.tsv"
    cmp "$d/before/all-check.tsv" "$r/all-check.tsv"
    for file in "$d/finite/"*.yu; do
        timeout 32 "$r/yuami" run "$file" >"$r/answer"
        cmp "${file%.yu}.out" "$r/answer"
    done
done
sed -e 's/len(cases) == 177/len(cases) == 549/' -e 's/results.tsv/all-check.tsv/g' \
    "$here/../2027-01-01-linear-resume/summarize.py" | python3 -B - "$d" >"$out/check.tsv"
cat "$out/check.tsv"
