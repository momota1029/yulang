#!/usr/bin/env bash
set -euo pipefail
ulimit -s 65536
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off PYTHONDONTWRITEBYTECODE=1
here=$(realpath "$(dirname "$0")")
prev=$here/../2027-01-01-matrix-powers
d=$(realpath "$1")
if [[ $2 == prepare ]]; then
    bash "$prev/../2027-01-01-recurrence-batches/check.sh" "$d" prepare
    python3 -B "$prev/inputs.py" "$d"
    python3 -B "$prev/other/fib.py" --oracle "$d/large/digits1000000.out"
    python3 -B "$here/inputs.py" "$d"
    exit
fi
out=$(realpath "$2")
mkdir "$d/prior"
bash "$prev/check.sh" "$d" "$d/prior"
for table in calls.tsv check.tsv depth.tsv million.sha256; do
    cmp "$d/prior/$table" "$prev/$table"
done
for v in before after latest normal; do
    r=$d/$v
    "$r/probe" "$d/extra/"*.yu >"$r/extra.tsv"
    "$r/check" "$d/extra/"*.yu >"$r/extra-depth.tsv"
    test "$(wc -l <"$r/extra-depth.tsv")" = 90
    cat "$r/complete.tsv" "$r/extra-depth.tsv" >"$r/all.tsv"
    cmp "$d/before/all.tsv" "$r/all.tsv"
    for file in "$d/extra/"*.yu "$d/large/"*.yu; do
        timeout 30 "$r/yuami" run "$file" >"$r/answer"
        cmp "${file%.yu}.out" "$r/answer"
    done
done
sed -e 's/len(cases) == 177/len(cases) == 251/' -e 's/results.tsv/all.tsv/g' \
    "$prev/../2027-01-01-linear-resume/summarize.py" | python3 -B - "$d" >"$out/check.tsv"
(cd "$d/extra" && sha256sum digits*.out) >"$out/digits.sha256"
python3 -B "$here/coordinates.py" "$d"
