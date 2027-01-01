#!/usr/bin/env bash
set -euo pipefail
ulimit -s 65536
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off PYTHONDONTWRITEBYTECODE=1
here=$(realpath "$(dirname "$0")")
prev=$here/../2027-01-01-minimal-polynomials
d=$(realpath "$1")
if [[ $2 == prepare ]]; then
    bash "$prev/check.sh" "$d" prepare
    python3 -B "$here/inputs.py" "$d" huge
    exit
fi
out=$(realpath "$2")
mkdir "$d/previous-check"
bash "$prev/check.sh" "$d" "$d/previous-check"
for table in check.tsv digits.sha256; do
    cmp "$d/previous-check/$table" "$prev/$table"
done
python3 -B "$here/orders.py" "$d"
for v in before after latest normal; do
    r=$d/$v
    "$r/probe" "$d/wide/"*.yu >"$r/observed.tsv"
    test "$(wc -l <"$r/observed.tsv")" = 37
    cmp "$d/before/observed.tsv" "$r/observed.tsv"
    "$r/check" "$d/wide/"*.yu >"$r/wide-depth.tsv"
    test "$(wc -l <"$r/wide-depth.tsv")" = 180
    cat "$r/all.tsv" "$r/wide-depth.tsv" >"$r/combined.tsv"
    cmp "$d/before/combined.tsv" "$r/combined.tsv"
    for file in "$d/wide/"*.yu; do
        timeout 30 "$r/yuami" run "$file" >"$r/answer"
        cmp "${file%.yu}.out" "$r/answer"
    done
    if [[ $v == latest || $v == normal ]]; then
        timeout 35 "$r/yuami" run "$d/huge/million.yu" >"$r/answer"
        cmp "$d/large/digits1000000.out" "$r/answer"
    fi
done
cp "$d/latest/observed.tsv" "$out/observed.tsv"
sed -e 's/len(cases) == 177/len(cases) == 287/' -e 's/results.tsv/combined.tsv/g' \
    "$here/../2027-01-01-linear-resume/summarize.py" | python3 -B - "$d" >"$out/check.tsv"
(cd "$d/wide" && sha256sum digits*.out) >"$out/digits.sha256"
for v in before latest; do
    "$d/$v/depth" "$d/wide/"{resume256,pair512,pair513}.yu >"$d/$v/boundaries.tsv"
    test "$(wc -l <"$d/$v/boundaries.tsv")" = 3111
done
cmp "$d/before/boundaries.tsv" "$d/latest/boundaries.tsv"
awk -F '\t' 'BEGIN {OFS="\t";print "case","first_success"}
    $3 ~ /^Ok/ {if (!seen[$1]++) print $1,$2}
    $3 ~ /^Err/ && seen[$1] {exit 1}' "$d/latest/boundaries.tsv" >"$out/depth.tsv"
test "$(wc -l <"$out/depth.tsv")" = 4
cat "$out/depth.tsv"
