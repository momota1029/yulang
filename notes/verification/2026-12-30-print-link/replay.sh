set -euo pipefail
v=$PWD/notes/verification
m=$v/2026-12-30-typesetting-costs
d=$v/2026-12-30-print-link
p=$v/2026-12-30-print-images
w=$(bash "$d/versions.sh" "$(mktemp -d)/work")
echo "$w"
bash "$m/build.sh" "$w" edits linear
bash "$p/measure.sh" "$w" linear "$v/2026-12-30-print-edits/edit.py" 12 15 2
ulimit -s 65536
export XDG_CACHE_HOME=$w/both SOURCE_DATE_EPOCH=1800000000
mkdir -m700 "$XDG_CACHE_HOME"
taskset -c 2 python3 -B "$m/pages.py" "$w/paired" --pair --rounds 21 \
    --engine Yuami "$w/linear-plain/yuami" --engine Base "$w/edits-plain/yuami" >"$w/paired.csv"
python3 -B "$m/pages.py" "$w/paired.csv"
