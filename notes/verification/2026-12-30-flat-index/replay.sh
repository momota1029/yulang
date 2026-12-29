# Recreate the same inputs without timing any source preparation.
set -euo pipefail
v=$PWD/notes/verification
d=$v/2026-12-30-flat-index
r=$v/2026-12-30-print-languages
f=$v/2026-12-30-formula-frames
m=$v/2026-12-30-typesetting-costs
p=$v/2026-12-30-print-pages/paired.py
: "${YUMARK_FONTS:?absolute font directory}"
ulimit -s 65536
export SOURCE_DATE_EPOCH=1800000000
unset YULANG_CACHE YUAMI_CACHE MIMALLOC_ALLOW_THP MIMALLOC_PURGE_DELAY
case ${1:-part} in
    part) tag=part; config=$d; cpu=16; names=(full part);;
    book) tag=book; config=$v/2026-12-30-outline-fields; cpu=2; names=(full part book);;
    *) exit 2;;
esac
w=$(bash "$config/versions.sh" "$(mktemp -d)/work")
echo "$w"
bash "$m/build.sh" "$w" "${names[@]}"
a=$w/full-plain
b=$w/$tag-plain
python3 -B -c 'from runpy import run_path;from pathlib import Path;import sys;run_path(sys.argv[1])["sources"](Path(sys.argv[2]))' "$m/pages.py" "$w/input"
for case in short paper math long; do
    (cd "$w/input/$case"; YULANG_CACHE=off YUAMI_CACHE=off "$a/yuami" article.yu -o Main-default.pdf)
done
taskset -c "$cpu" python3 -B "$p" "$w/warm" "$w/input" "$w/full" \
    "$a/yuami" "$b/yuami" warm 16 binary >"$w/warm.csv"
python3 -B "$p" "$w/warm.csv"
if [[ $tag == book ]]; then
    taskset -c 4 python3 -B "$p" "$w/cold" "$w/input" "$w/full" \
        "$a/yuami" "$b/yuami" cold 12 binary >"$w/cold.csv"
    python3 -B "$p" "$w/cold.csv"
    taskset -c 2 python3 -B "$v/2026-12-30-print-edits/flow.py" \
        "$w/revisions" "$b/yuami" >"$w/revisions.csv"
else
    : "${NUMPY_PYTHON:?absolute path to a Python with NumPy}"
    taskset -c 4 python3 -B "$d/compare.py" "$w/wide" "$a" "$b" \
        "$NUMPY_PYTHON" 12 >"$w/wide.csv"
    python3 -B "$d/compare.py" "$w/wide.csv"
    "$w/wide/script-B" 1 "$d/basic.yu"
fi
taskset -c 10 python3 -B "$f/formulas.py" "$w/verified" \
    "$a/yuami" "$b/yuami" >"$w/verified.csv"
taskset -c 8 bash "$r/corpus.sh" "$w/outputs" "$w/full" "$a" "$b"
for version in "${names[@]}"; do
    taskset -c 14 bash "$f/words.sh" "$w/$version-plain" "$w/words-$version" \
        "$w/input/"{short,paper,math,long}/article.yu "$w/full/examples/"yumark_{paths,graphics}/main.yu
    taskset -c 6 bash "$r/visits.sh" "$w/profile" "$w/$version-plain/yuami" "$version" "$w/input"
done
