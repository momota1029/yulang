set -euo pipefail
: "${YUMARK_FONTS:?absolute path to the three fonts}"
v=$PWD/notes/verification
m=$v/2026-12-30-typesetting-costs
d=$v/2026-12-30-formula-frames
g=$v/2026-12-30-glyph-steps
w=$(bash "$g/versions.sh" "$(mktemp -d)/work")
echo "$w"
bash "$m/build.sh" "$w" shape draw
ulimit -s 65536
export SOURCE_DATE_EPOCH=1800000000 XDG_CACHE_HOME=$w/cache
mkdir -m700 "$XDG_CACHE_HOME"
taskset -c 4 python3 -B "$m/pages.py" "$w/paired" --pair --rounds 12 \
    --engine Yuami "$w/draw-plain/yuami" --engine Base "$w/shape-plain/yuami" >"$w/paired.csv"
python3 -B "$m/pages.py" "$w/paired.csv"
taskset -c 14 python3 -B "$d/formulas.py" "$w/formulas" \
    "$w/shape-plain/yuami" "$w/draw-plain/yuami" >"$w/verified.csv"
for label in shape draw;do
    taskset -c 14 bash "$d/words.sh" "$w/$label-plain" "$w/words-$label" \
      "$w/paired/"{short,paper,math,long}/article.yu "$w/input/examples/"yumark_{paths,graphics}/main.yu
done
taskset -c 14 python3 -B "$g/letters.py" "$w/letters" "$w/draw-plain/yuami" \
    "$w/shape" "$w/draw" >"$w/letters.txt"
taskset -c 14 python3 -B "$m/pages.py" "$w/recheck" --pair --rounds 21 \
    --engine Yuami "$w/draw-plain/yuami" --engine Base "$w/shape-plain/yuami" >"$w/recheck.csv"
python3 -B "$m/pages.py" "$w/recheck.csv"
cd "$w/paired/paper"
for label in shape draw; do
    taskset -c 16 bash "$d/instructions.sh" "$w/$label-plain/yuami" "$w" "$label" | tee -a "$w/ir.tsv"
    callgrind_annotate --auto=no --inclusive=yes --threshold=99 "$w/$label.cg" >"$w/$label-incl.txt"
done
