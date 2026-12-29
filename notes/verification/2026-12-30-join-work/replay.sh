set -euo pipefail
v=$PWD/notes/verification
d=$v/2026-12-30-join-work
m=$v/2026-12-30-typesetting-costs
f=$v/2026-12-30-formula-frames
w=$(bash "$d/versions.sh" "$(mktemp -d)/work")
echo "$w"
bash "$m/build.sh" "$w" draw joins
export SOURCE_DATE_EPOCH=1800000000 XDG_CACHE_HOME="$w/cache"
mkdir -m700 "$XDG_CACHE_HOME"
ulimit -s 65536
taskset -c 2 python3 -B "$m/pages.py" "$w/paired" --pair --rounds 12 \
    --engine Yuami "$w/joins-plain/yuami" --engine Base "$w/draw-plain/yuami" >"$w/paired.csv"
python3 -B "$m/pages.py" "$w/paired.csv"
taskset -c 14 python3 -B "$f/formulas.py" "$w/verified" \
    "$w/draw-plain/yuami" "$w/joins-plain/yuami" >"$w/verified.csv"
cd "$w/paired/paper"
for label in draw joins; do
    taskset -c 16 bash "$f/instructions.sh" "$w/$label-plain/yuami" "$w" "$label" | tee -a "$w/ir.tsv"
    callgrind_annotate --auto=no --inclusive=yes --threshold=99 "$w/$label.cg" >"$w/$label-incl.txt"
done
