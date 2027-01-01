#!/usr/bin/env bash
set -euo pipefail
ulimit -s 65536
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off PYTHONDONTWRITEBYTECODE=1
here=$(realpath "$(dirname "$0")")
prev=$here/../2027-01-01-tropical-folds
d=$(realpath "$1")
if [[ $2 == prepare ]]; then
    bash "$prev/check.sh" "$d" prepare
    python3 -B "$here/inputs.py" "$d/bools"
    exit
fi
out=$(realpath "$2")
mkdir "$d/tropical-check"
bash "$prev/check.sh" "$d" "$d/tropical-check"
cmp "$d/tropical-check/check.tsv" "$prev/check.tsv"
for v in before after latest normal; do
    r=$d/$v
    "$r/probe" "$d/bools/"*.yu >"$r/boolean.tsv"
    test "$(wc -l <"$r/boolean.tsv")" = 88
    cmp "$d/before/boolean.tsv" "$r/boolean.tsv"
    "$r/check" "$d/bools/"*.yu >"$r/boolean-depth.tsv"
    test "$(wc -l <"$r/boolean-depth.tsv")" = 435
    cat "$r/complete-check.tsv" "$r/boolean-depth.tsv" >"$r/rig.tsv"
    cmp "$d/before/rig.tsv" "$r/rig.tsv"
    for file in "$d/bools/"*.yu; do
        timeout 32 "$r/yuami" run "$file" >"$r/answer"
        cmp "${file%.yu}.out" "$r/answer"
    done
done
sed -e 's/len(cases) == 177/len(cases) == 449/' -e 's/results.tsv/rig.tsv/g' \
    "$here/../2027-01-01-linear-resume/summarize.py" | python3 -B - "$d" >"$out/check.tsv"
cat "$out/check.tsv"
