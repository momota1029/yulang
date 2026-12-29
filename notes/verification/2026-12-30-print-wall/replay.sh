set -euo pipefail
: "${YUMARK_FONTS:?absolute font directory}"
ulimit -s 65536
v=$PWD/notes/verification
m=$v/2026-12-30-typesetting-costs
r=$v/2026-12-30-render-builds
d=$v/2026-12-30-print-wall
w=$(bash "$r/versions.sh" "$(mktemp -d)/work")
echo "$w"
cp -a "$w/full" "$w/probed"
python3 -B "$d/split.py" "$w/probed"
bash "$m/build.sh" "$w" full probed
export SOURCE_DATE_EPOCH=1800000000 XDG_CACHE_HOME=$w/first
mkdir -m700 "$XDG_CACHE_HOME"
taskset -c 2 python3 -B "$m/pages.py" "$w/pages" --pair --rounds 0 \
    --engine Main "$w/full-plain/yuami" >"$w/initial.csv"
taskset -c 2 python3 -B "$d/bench.py" "$w/partial" "$w/pages" "$w/probed-plain/yuami" 12 >"$w/partial.csv"
python3 -B "$d/bench.py" "$w/partial.csv"
