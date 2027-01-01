#!/usr/bin/env bash
set -euo pipefail
ulimit -s 65536
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off PYTHONDONTWRITEBYTECODE=1
here=$(realpath "$(dirname "$0")")
prev=$here/../2027-01-01-ordered-blocks
d=$(realpath "$1")
if [[ $2 == prepare ]]; then
    bash "$prev/check.sh" "$d" prepare
    python3 -B "$here/inputs.py" "$d/paths"
    python3 -B "$here/coordinates.py" "$d/transitions"
    exit
fi
out=$(realpath "$2")
mkdir "$d/ordered-check"
bash "$prev/check.sh" "$d" "$d/ordered-check"
for f in check.tsv depth.tsv observed.tsv digits.sha256; do
    cmp "$d/ordered-check/$f" "$prev/$f"
done
for v in before after latest normal; do
    r=$d/$v
    "$r/probe" "$d/transitions/"*.yu >"$r/transition-probe.tsv"
    test "$(wc -l <"$r/transition-probe.tsv")" = 57
    cmp "$d/before/transition-probe.tsv" "$r/transition-probe.tsv"
    "$r/probe" "$d/paths/"*.yu >"$r/tropical.tsv"
    test "$(wc -l <"$r/tropical.tsv")" = 29
    cmp "$d/before/tropical.tsv" "$r/tropical.tsv"
    "$r/check" "$d/paths/"*.yu >"$r/tropical-depth.tsv"
    test "$(wc -l <"$r/tropical-depth.tsv")" = 140
    cat "$r/checked.tsv" "$r/tropical-depth.tsv" >"$r/complete-check.tsv"
    cmp "$d/before/complete-check.tsv" "$r/complete-check.tsv"
    for file in "$d/paths/"*.yu; do
        timeout 32 "$r/yuami" run "$file" >"$r/answer"
        cmp "${file%.yu}.out" "$r/answer"
    done
done
sed -e 's/len(cases) == 177/len(cases) == 362/' -e 's/results.tsv/complete-check.tsv/g' \
    "$here/../2027-01-01-linear-resume/summarize.py" | python3 -B - "$d" >"$out/check.tsv"
cat "$out/check.tsv"
