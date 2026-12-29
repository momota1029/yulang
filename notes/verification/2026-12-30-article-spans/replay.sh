set -euo pipefail
: "${YUMARK_FONTS:?absolute font directory}"
ulimit -s 65536
v=$PWD/notes/verification
d=$v/2026-12-30-article-spans
m=$v/2026-12-30-typesetting-costs
r=$v/2026-12-30-print-languages
f=$v/2026-12-30-formula-frames
p=$v/2026-12-30-print-pages
w=$(bash "$d/versions.sh" "$(mktemp -d)/work")
echo "$w"
bash "$m/build.sh" "$w" full spans
export SOURCE_DATE_EPOCH=1800000000 XDG_CACHE_HOME=$w/first
unset YUAMI_CACHE YULANG_CACHE MIMALLOC_ALLOW_THP MIMALLOC_PURGE_DELAY
mkdir -m700 "$XDG_CACHE_HOME"
a=$w/full-plain
b=$w/spans-plain
taskset -c 2 python3 -B "$m/pages.py" "$w/pages" --pair --rounds 0 --engine Main "$a/yuami" >"$w/initial.csv"
taskset -c 2 python3 -B "$p/paired.py" "$w/warm" "$w/pages" "$w/full" \
    "$a/yuami" "$b/yuami" warm 16 binary >"$w/warm.csv"
python3 -B "$p/paired.py" "$w/warm.csv"
taskset -c 10 bash "$r/corpus.sh" "$w/outputs" "$w/full" "$a" "$b"
taskset -c 6 python3 -B "$f/formulas.py" "$w/verified" \
    "$a/yuami" "$b/yuami" >"$w/verified.csv"
taskset -c 18 bash "$r/visits.sh" "$w/profile" "$b/yuami" spans "$w/pages"
sed -e 's/for case in paper long/for case in short math/' -e 's/for mode in off same/for mode in same/' "$r/visits.sh" >"$w/small.sh"
for tag in full spans; do
    taskset -c 8 bash "$w/small.sh" "$w/small" "$w/$tag-plain/yuami" "$tag" "$w/pages"
done
