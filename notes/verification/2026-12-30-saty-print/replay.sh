set -euo pipefail
: "${YUMARK_FONTS:?absolute font directory}"
ulimit -s 65536
v=$PWD/notes/verification
d=$v/2026-12-30-saty-print
r=$d
m=$v/2026-12-30-typesetting-costs
p=$v/2026-12-30-print-labels
w=$(bash "$p/versions.sh" "$(mktemp -d)/work")
echo "$w"
bash "$m/build.sh" "$w" full labels
export SOURCE_DATE_EPOCH=1800000000
unset YUAMI_CACHE YULANG_CACHE MIMALLOC_ALLOW_THP MIMALLOC_PURGE_DELAY
a=$w/full-plain
b=$w/labels-plain
taskset -c 2 python3 -B "$r/compare.py" "$w/aligned" "$a/yuami" "$b/yuami" 12 >"$w/aligned.csv"
python3 -B "$r/compare.py" "$w/aligned.csv"
python3 -B "$v/2026-12-30-render-builds/spread.py" "$w/aligned.csv"
