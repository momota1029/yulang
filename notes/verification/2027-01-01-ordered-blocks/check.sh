#!/usr/bin/env bash
set -euo pipefail
ulimit -s 65536
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off PYTHONDONTWRITEBYTECODE=1
here=$(realpath "$(dirname "$0")")
prev=$here/../2027-01-01-repeated-resume
d=$(realpath "$1")
count=31
if [[ ${3:-final} == initial ]]; then count=25; fi
if [[ $2 == prepare ]]; then
    bash "$prev/check.sh" "$d" prepare
    python3 -B "$here/inputs.py" "$d/blocks" "$d/edges"
    if [[ $count == 25 ]]; then
        mkdir "$d/short"
        mv "$d/blocks/"{plain,local}{7,8,32}.{yu,out} "$d/short/"
    fi
    exit
fi
out=$(realpath "$2")
mkdir "$d/earlier-checks"
bash "$prev/check.sh" "$d" "$d/earlier-checks"
for table in check.tsv depth.tsv observed.tsv; do
    cmp "$d/earlier-checks/$table" "$prev/$table"
done
for v in before after latest normal; do
    r=$d/$v
    "$r/probe" "$d/edges/"*.yu >"$r/edge-observed.tsv"
    test "$(wc -l <"$r/edge-observed.tsv")" = 97
    cmp "$d/before/edge-observed.tsv" "$r/edge-observed.tsv"
    "$r/probe" "$d/blocks/"*.yu >"$r/extra-observed.tsv"
    test "$(wc -l <"$r/extra-observed.tsv")" = "$((count+1))"
    cmp "$d/before/extra-observed.tsv" "$r/extra-observed.tsv"
    "$r/check" "$d/blocks/"*.yu >"$r/extra-depth.tsv"
    test "$(wc -l <"$r/extra-depth.tsv")" = "$((5*count))"
    cat "$r/total.tsv" "$r/extra-depth.tsv" >"$r/checked.tsv"
    cmp "$d/before/checked.tsv" "$r/checked.tsv"
    for file in "$d/blocks/"*.yu; do
        timeout 35 "$r/yuami" run "$file" >"$r/answer"
        cmp "${file%.yu}.out" "$r/answer"
    done
done
cp "$d/latest/extra-observed.tsv" "$out/observed.tsv"
sed -e "s/len(cases) == 177/len(cases) == $((303+count))/" -e 's/results.tsv/checked.tsv/g' \
    "$here/../2027-01-01-linear-resume/summarize.py" | python3 -B - "$d" >"$out/check.tsv"
(cd "$d/blocks" && sha256sum digits*.out) >"$out/digits.sha256"
for v in before latest; do
    "$d/$v/cut" "$d/blocks/cut.yu" >"$d/$v/ordered-cut.tsv"
    test "$(wc -l <"$d/$v/ordered-cut.tsv")" = 34
done
cmp "$d/before/ordered-cut.tsv" "$d/latest/ordered-cut.tsv"
awk -F '\t' 'BEGIN {OFS="\t";print "case","first_success"}
    $3 ~ /^Ok/ {if (!seen[$1]++) print $1,$2}
    $3 ~ /^Err/ && seen[$1] {exit 1}' "$d/latest/ordered-cut.tsv" >"$out/depth.tsv"
test "$(wc -l <"$out/depth.tsv")" = 2
cat "$out/depth.tsv"
