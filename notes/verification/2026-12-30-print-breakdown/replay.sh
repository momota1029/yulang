set -euo pipefail
v=$PWD/notes/verification
m=$v/2026-12-30-typesetting-costs
d=$v/2026-12-30-print-breakdown
f=$v/2026-12-30-print-compiler
w=$(bash "$d/versions.sh" "$(mktemp -d)/work")
echo "$w"
bash "$m/build.sh" "$w" sites scalars
export SOURCE_DATE_EPOCH=1800000000 XDG_CACHE_HOME="$w/storage"
mkdir -m700 "$XDG_CACHE_HOME"
ulimit -s 65536
taskset -c 4 python3 -B "$m/pages.py" "$w/cases" --pair --rounds 0 \
    --engine Yuami "$w/scalars-plain/yuami" >"$w/cases.csv"
for k in paper short math paths graphics; do
    if [[ $k == paths || $k == graphics ]]; then
        file=$w/input/examples/yumark_$k/main.yu
    else
        file=$w/cases/$k/article.yu
    fi
    (cd "$(dirname "$file")"
     YUAMI_CACHE=off YULANG_CACHE=off taskset -c 6 "$w/sites-plain/yuami" "$(basename "$file")" \
        -o "$w/$k.pdf" 2>"$w/$k-sites.tsv")
    if [[ $file == */article.yu ]]; then cmp "$w/$k.pdf" "$w/cases/$k/Yuami-default.pdf"; fi
done
python3 -B "$f/where.py" "$w/sites/lib/std" "$w/paper-sites.tsv" >"$w/function.tsv"
taskset -c 2 python3 -B "$d/stages.py" "$w/load" "$w/sites-plain/yuami" "$w/cases" >"$w/timing.csv"
python3 -B "$d/stages.py" "$w/timing.csv"
