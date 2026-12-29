set -euo pipefail
v=$PWD/notes/verification
m=$v/2026-12-30-typesetting-costs
d=$v/2026-12-30-scalar-images
p=$v/2026-12-30-print-images
w=$(bash "$d/versions.sh" "$(mktemp -d)/work")
echo "$w"
bash "$m/build.sh" "$w" bytes scalars
bash "$p/measure.sh" "$w" scalars
ulimit -s 65536
export XDG_CACHE_HOME=$w/both SOURCE_DATE_EPOCH=1800000000
mkdir -m700 "$XDG_CACHE_HOME"
taskset -c 14 python3 -B "$m/pages.py" "$w/paired" --pair --rounds 21 \
    --engine Yuami "$w/scalars-plain/yuami" --engine Base "$w/bytes-plain/yuami" >"$w/paired.csv"
python3 -B "$m/pages.py" "$w/paired.csv"
