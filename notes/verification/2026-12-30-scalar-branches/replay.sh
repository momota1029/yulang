set -euo pipefail
v=$PWD/notes/verification
d=$v/2026-12-30-scalar-branches
m=$v/2026-12-30-typesetting-costs
f=$v/2026-12-30-formula-frames
w=$(bash "$d/versions.sh" "$(mktemp -d)/work")
echo "$w"
bash "$m/build.sh" "$w" draw choice
export SOURCE_DATE_EPOCH=1800000000 XDG_CACHE_HOME="$w/cache"
mkdir -m700 "$XDG_CACHE_HOME"
ulimit -s 65536
taskset -c 2 python3 -B "$m/pages.py" "$w/paired" --pair --rounds 12 \
    --engine Yuami "$w/choice-plain/yuami" --engine Base "$w/draw-plain/yuami" >"$w/paired.csv"
python3 -B "$m/pages.py" "$w/paired.csv"
taskset -c 14 python3 -B "$f/formulas.py" "$w/verified" \
    "$w/draw-plain/yuami" "$w/choice-plain/yuami" >"$w/verified.csv"
taskset -c 14 bash "$f/words.sh" "$w/choice-plain" "$w/words-after" \
    "$w/paired/"{short,paper,math,long}/article.yu "$w/input/examples/"yumark_{paths,graphics}/main.yu >"$w/words-after.tsv"
MIMALLOC_ALLOW_THP=0 taskset -c 2 python3 -B "$m/pages.py" "$w/steady" --pair --rounds 18 \
    --engine Yuami "$w/choice-plain/yuami" --engine Base "$w/draw-plain/yuami" >"$w/steady.csv"
python3 -B "$m/pages.py" "$w/steady.csv"
cd "$w/paired/paper"
for label in draw choice; do
    taskset -c 16 bash "$f/instructions.sh" "$w/$label-plain/yuami" "$w" "$label" | tee -a "$w/ir.tsv"
    callgrind_annotate --auto=no --inclusive=yes --threshold=99 "$w/$label.cg" >"$w/$label-incl.txt"
done
