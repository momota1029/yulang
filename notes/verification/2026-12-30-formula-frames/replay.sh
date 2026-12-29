set -euo pipefail
: "${YUMARK_FONTS:?absolute path to the three fonts}"
v=$PWD/notes/verification
m=$v/2026-12-30-typesetting-costs
d=$v/2026-12-30-formula-frames
w=$(bash "$d/versions.sh" "$(mktemp -d)/work")
echo "$w"
bash "$m/build.sh" "$w" input shape
ulimit -s 65536
export SOURCE_DATE_EPOCH=1800000000 XDG_CACHE_HOME=$w/cache
mkdir -m700 "$XDG_CACHE_HOME"
taskset -c 4 python3 -B "$m/pages.py" "$w/paired" --pair --rounds 12 \
    --engine Yuami "$w/shape-plain/yuami" --engine Base "$w/input-plain/yuami" >"$w/paired.csv"
python3 -B "$m/pages.py" "$w/paired.csv"
taskset -c 14 python3 -B "$d/formulas.py" "$w/formulas" \
    "$w/input-plain/yuami" "$w/shape-plain/yuami" >"$w/verified.csv"
for label in input shape;do
    taskset -c 14 bash "$d/words.sh" "$w/$label-plain" "$w/words-$label" \
      "$w/paired/"{short,paper,math,long}/article.yu "$w/input/examples/"yumark_{paths,graphics}/main.yu
done
