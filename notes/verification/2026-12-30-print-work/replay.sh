set -euo pipefail
: "${YUMARK_FONTS:?absolute font directory}"
ulimit -s 65536
v=$PWD/notes/verification
m=$v/2026-12-30-typesetting-costs
d=$v/2026-12-30-print-work
w=$(bash "$v/2026-12-30-render-builds/versions.sh" "$(mktemp -d)/work")
echo "$w"
cp -a "$w/full" "$w/work"
python3 -B "$d/instrument.py" "$w/work"
cp -a "$w/work" "$w/split"
python3 -B "$d/split.py" "$w/split"
bash "$m/build.sh" "$w" full work split
export SOURCE_DATE_EPOCH=1800000000 XDG_CACHE_HOME=$w/first
mkdir -m700 "$XDG_CACHE_HOME"
taskset -c 2 python3 -B "$m/pages.py" "$w/pages" --pair --rounds 0 \
    --engine Main "$w/full-plain/yuami" >"$w/initial.csv"
for pair in work:trace split:details; do
    name=${pair%:*}
    out=${pair#*:}
    taskset -c 2 python3 -B "$d/collect.py" "$w/$out" "$w/full" "$w/pages" \
        "$w/full-plain/yuami" "$w/$name-plain/yuami" 5 >"$w/$out.csv"
    awk -F, 'NR == 1 || ++seen[$1,$2] <= 10 || ($2 == "expand" && $3 == "lib/std/control/flow.yu")' "$w/$out/locations.csv" >"$w/$out-top.csv"
done
