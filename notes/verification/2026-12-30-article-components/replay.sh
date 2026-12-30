set -euo pipefail
: "${YUMARK_FONTS:?absolute font directory}"
ulimit -s 65536
v=$PWD/notes/verification
m=$v/2026-12-30-typesetting-costs
d=$v/2026-12-30-article-components
w=$(bash "$v/2026-12-30-print-labels/versions.sh" "$(mktemp -d)/work")
echo "$w"
cp -a "$w/book" "$w/phases"
python3 -B "$v/2026-12-30-resolve-waves/probes.py" "$w/phases"
python3 -B "$d/inject.py" "$w/phases"
bash "$m/build.sh" "$w" book phases
export SOURCE_DATE_EPOCH=1800000000 XDG_CACHE_HOME=$w/first
mkdir -m700 "$XDG_CACHE_HOME"
taskset -c 6 python3 -B "$m/pages.py" "$w/pages" --pair --rounds 0 \
    --engine Main "$w/book-plain/yuami" >"$w/initial.csv"
taskset -c 6 python3 -B "$d/explore.py" "$w/results" "$w/pages" \
    "$w/book-plain/yuami" "$w/phases-plain/yuami" "$w" >"$w/steps.csv"
