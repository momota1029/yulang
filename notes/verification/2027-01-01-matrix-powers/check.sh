#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off PYTHONDONTWRITEBYTECODE=1
ulimit -s 65536
here=$(realpath "$(dirname "$0")")
d=$(realpath "$1")
out=$(realpath "$2")
prev=$here/../2027-01-01-recurrence-batches
for v in before after normal latest; do
    r=$d/$v
    "$r/probe" "$d/powers/"*.yu >"$r/matrix.tsv"
    "$r/check" "$d/powers/"*.yu >"$r/matrix-depth.tsv"
    test "$(wc -l <"$r/matrix-depth.tsv")" = 90
    cat "$r/results.tsv" "$r/matrix-depth.tsv" >"$r/complete.tsv"
    cmp "$r/complete.tsv" "$d/before/complete.tsv"
    for file in "$d/powers/"*.yu; do
        "$r/yuami" run "$file" >"$r/answer"
        cmp "${file%.yu}.out" "$r/answer"
    done
    if [[ $v == normal || $v == latest ]]; then
        for file in "$d/large/"*.yu; do
            timeout 30 "$r/yuami" run "$file" >"$r/answer"
            cmp "${file%.yu}.out" "$r/answer"
        done
    fi
done
cmp "$d/before/matrix.tsv" "$d/after/matrix.tsv"
cmp "$d/normal/matrix.tsv" "$d/latest/matrix.tsv"
cp "$d/before/matrix.tsv" "$out/old.tsv"
cp "$d/normal/matrix.tsv" "$out/new.tsv"
sed -e 's/len(cases) == 177/len(cases) == 233/' -e 's/results.tsv/complete.tsv/g' \
    "$here/../2027-01-01-linear-resume/summarize.py" | python3 -B - "$d" >"$out/check.tsv"
sed '/if build in ("before", "after"):/,+1d' "$here/../2027-01-01-helper-resume/permutations.py" |
    python3 -B - "$d"
python3 -B "$prev/variants.py" "$d"
python3 -B "$prev/ranges.py" "$d"
python3 -B "$here/../2027-01-01-unified-vm/check.py" "$d" >"$d/cli.tsv"
cmp "$d/cli.tsv" "$prev/cli.tsv"
(cd "$d/large" && sha256sum digits1000000.out) >"$out/million.sha256"
bash "$here/calls.sh" "$d" "$out"
python3 -B "$here/orbits.py" "$d"
