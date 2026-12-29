set -euo pipefail
: "${YUMARK_FONTS:?absolute font directory}"
ulimit -s 65536
v=$PWD/notes/verification
d=$v/2026-12-30-render-builds
r=$v/2026-12-30-print-languages
m=$v/2026-12-30-typesetting-costs
f=$v/2026-12-30-formula-frames
w=$(bash "$d/versions.sh" "$(mktemp -d)/work")
echo "$w"
bash "$m/build.sh" "$w" main2 full
export SOURCE_DATE_EPOCH=1800000000
unset YUAMI_CACHE YULANG_CACHE MIMALLOC_ALLOW_THP MIMALLOC_PURGE_DELAY
a=$w/main2-plain
b=$w/full-plain
taskset -c 2 python3 -B "$r/compare.py" "$w/final" "$a/yuami" "$b/yuami" 12 >"$w/final.csv"
python3 -B "$r/compare.py" "$w/final.csv"
python3 -B "$d/spread.py" "$w/final.csv"
taskset -c 6 python3 -B "$v/2026-12-30-print-edits/flow.py" \
    "$w/revisions" "$b/yuami" >"$w/revisions.csv"
taskset -c 14 python3 -B "$f/formulas.py" "$w/verified" \
    "$a/yuami" "$b/yuami" >"$w/verified.csv"
taskset -c 10 bash "$r/corpus.sh" "$w/outputs" "$w/full" "$a" "$b"
for tag in main2 full; do
    taskset -c 18 bash "$f/words.sh" "$w/$tag-plain" "$w/words-$tag" \
        "$w/final/"{short,paper,math,long}/article.yu "$w/full/examples/"yumark_{paths,graphics}/main.yu
    taskset -c 16 bash "$r/visits.sh" "$w/profile" "$w/$tag-plain/yuami" "$tag" "$w/final"
done
