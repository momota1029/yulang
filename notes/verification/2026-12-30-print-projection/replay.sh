set -euo pipefail
: "${YUMARK_FONTS:?absolute font directory}"
ulimit -s 65536
v=$PWD/notes/verification
d=$v/2026-12-30-print-projection
m=$v/2026-12-30-typesetting-costs
r=$v/2026-12-30-print-languages
f=$v/2026-12-30-formula-frames
p=$v/2026-12-30-print-pages
w=$(bash "$d/versions.sh" "$(mktemp -d)/work")
echo "$w"
bash "$m/build.sh" "$w" full projected
export SOURCE_DATE_EPOCH=1800000000 XDG_CACHE_HOME=$w/first
unset YUAMI_CACHE YULANG_CACHE MIMALLOC_ALLOW_THP MIMALLOC_PURGE_DELAY
mkdir -m700 "$XDG_CACHE_HOME"
a=$w/full-plain
b=$w/projected-plain
taskset -c 4 python3 -B "$m/pages.py" "$w/pages" --pair --rounds 0 --engine Main "$a/yuami" >"$w/initial.csv"
taskset -c 4 python3 -B "$p/paired.py" "$w/edit" "$w/pages" "$w/full" \
    "$a/yuami" "$b/yuami" edit 16 binary >"$w/edit.csv"
python3 -B "$p/paired.py" "$w/edit.csv"
for tag in full projected; do
    taskset -c 4 bash "$d/edit-work.sh" "$w/profile" "$w/$tag-plain/yuami" "$tag" "$w/pages"
done
taskset -c 6 python3 -B "$v/2026-12-30-print-edits/flow.py" \
    "$w/revisions" "$b/yuami" >"$w/revisions.csv"
