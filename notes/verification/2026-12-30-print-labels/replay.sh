set -euo pipefail
: "${YUMARK_FONTS:?absolute font directory}"
ulimit -s 65536
v=$PWD/notes/verification
m=$v/2026-12-30-typesetting-costs
r=$v/2026-12-30-print-languages
f=$v/2026-12-30-formula-frames
d=$v/2026-12-30-print-ready
w=$(bash "$v/2026-12-30-print-labels/versions.sh" "$(mktemp -d)/work")
echo "$w"
export SOURCE_DATE_EPOCH=1800000000
unset YULANG_CACHE YUAMI_CACHE MIMALLOC_ALLOW_THP MIMALLOC_PURGE_DELAY
bash "$m/build.sh" "$w" book article labels
python3 -B -c 'from runpy import run_path;from pathlib import Path;import sys;run_path(sys.argv[1])["sources"](Path(sys.argv[2]))' "$m/pages.py" "$w/input"
a=$w/book-plain
b=$w/labels-plain
for case in short paper math long; do
    (cd "$w/input/$case"; YULANG_CACHE=off YUAMI_CACHE=off "$a/yuami" article.yu -o Main-default.pdf)
done
for version in book article labels; do
    bash "$d/build.sh" "$w/$version-plain" "$w/probe-$version" --cfg print_cache
done
taskset -c 8 python3 -B "$d/measure.py" "$w/compile" "$w/input" \
    "$w/probe-book" "$w/probe-article" 16 compile >"$w/compile.csv"
taskset -c 8 python3 -B "$d/measure.py" "$w/ready" "$w/input" \
    "$w/probe-book" "$w/probe-labels" 12 all >"$w/ready.csv"
python3 -B "$d/measure.py" "$w/compile.csv"
python3 -B "$d/measure.py" "$w/ready.csv"
taskset -c 10 python3 -B "$f/formulas.py" "$w/verified" \
    "$a/yuami" "$b/yuami" >"$w/verified.csv"
taskset -c 2 python3 -B "$v/2026-12-30-print-edits/flow.py" \
    "$w/revisions" "$b/yuami" >"$w/revisions.csv"
taskset -c 8 bash "$r/corpus.sh" "$w/outputs" "$w/book" "$a" "$b"
for version in book article labels; do
    taskset -c 6 bash "$r/visits.sh" "$w/profile" "$w/$version-plain/yuami" "$version" "$w/input"
done
