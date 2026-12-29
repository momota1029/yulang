set -euo pipefail
v=$PWD/notes/verification
m=$v/2026-12-30-typesetting-costs
d=$v/2026-12-30-print-call-sites
f=$v/2026-12-30-print-compiler
w=$(bash "$d/versions.sh" "$(mktemp -d)/work")
echo "$w"
bash "$m/build.sh" "$w" sites draw
export SOURCE_DATE_EPOCH=1800000000 XDG_CACHE_HOME="$w/storage"
mkdir -m700 "$XDG_CACHE_HOME"
ulimit -s 65536
taskset -c 4 python3 -B "$m/pages.py" "$w/cases" --pair --rounds 0 \
    --engine Yuami "$w/draw-plain/yuami" >"$w/cases.csv"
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
grep '^visit[[:space:]]sc-' "$w/paper-sites.tsv" | cut -f2,3,5,7,8 | LC_ALL=C sort > "$w/sites.tsv"
