#!/usr/bin/env bash
set -euo pipefail
ulimit -s 65536
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off PYTHONDONTWRITEBYTECODE=1
here=$(realpath "$(dirname "$0")")
wide=$here/../2027-01-01-wide-resume
prev=$here/../2027-01-01-linear-resume
d=$(realpath "$1")
if [[ $2 == prepare ]]; then
    bash "$wide/check.sh" "$d" prepare
    python3 -B "$here/inputs.py" "$d/repeat"
    exit
fi
out=$(realpath "$2")
mkdir "$d/wide-check"
bash "$wide/check.sh" "$d" "$d/wide-check"
for table in check.tsv digits.sha256 observed.tsv depth.tsv; do
    cmp "$d/wide-check/$table" "$wide/$table"
done
python3 -B "$here/orders.py" "$d/replies"
for v in before after latest normal; do
    r=$d/$v
    "$r/probe" "$d/replies/"*.yu >"$r/replies.tsv"
    test "$(wc -l <"$r/replies.tsv")" = 153
    cmp "$d/before/replies.tsv" "$r/replies.tsv"
    "$r/probe" "$d/repeat/"*.yu >"$r/repeat-observed.tsv"
    test "$(wc -l <"$r/repeat-observed.tsv")" = 17
    cmp "$d/before/repeat-observed.tsv" "$r/repeat-observed.tsv"
    "$r/check" "$d/repeat/"*.yu >"$r/repeat.tsv"
    test "$(wc -l <"$r/repeat.tsv")" = 80
    cat "$r/combined.tsv" "$r/repeat.tsv" >"$r/total.tsv"
    cmp "$d/before/total.tsv" "$r/total.tsv"
    for file in "$d/repeat/"*.yu; do
        timeout 30 "$r/yuami" run "$file" >"$r/answer"
        cmp "${file%.yu}.out" "$r/answer"
    done
done
cp "$d/latest/repeat-observed.tsv" "$out/observed.tsv"
sed -e 's/len(cases) == 177/len(cases) == 303/' -e 's/results.tsv/total.tsv/g' \
    "$prev/summarize.py" | python3 -B - "$d" >"$out/check.tsv"
sed 's/for depth in \[0, 1, 2, 8, 65536\]/for depth in 0..=33/' "$prev/compare.rs" >"$d/cut.rs"
for v in before latest; do
    r=$d/$v
    bash "$here/../2026-12-29-word-counts/link.sh" "$d/cut.rs" "$r/target/release" "$r/cut"
    "$r/cut" "$d/cases/"b_eff_mutual{48,49}.yu >"$r/cut.tsv"
    test "$(wc -l <"$r/cut.tsv")" = 68
done
cmp "$d/before/cut.tsv" "$d/latest/cut.tsv"
awk -F '\t' 'BEGIN {OFS="\t";print "case","first_success"}
    $3 ~ /^Ok/ {if (!seen[$1]++) print $1,$2}
    $3 ~ /^Err/ && seen[$1] {exit 1}' "$d/latest/cut.tsv" >"$out/depth.tsv"
test "$(wc -l <"$out/depth.tsv")" = 3
cat "$out/depth.tsv"
