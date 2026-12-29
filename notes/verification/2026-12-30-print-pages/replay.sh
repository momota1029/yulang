set -euo pipefail
: "${YUMARK_FONTS:?absolute font directory}"
ulimit -s 65536
v=$PWD/notes/verification
d=$v/2026-12-30-print-pages
m=$v/2026-12-30-typesetting-costs
p=$v/2026-12-30-print-languages
w=$(bash "$p/versions.sh" "$(mktemp -d)/work")
echo "$w"
bash "$m/build.sh" "$w" full
cli=$w/full-plain/yuami
export SOURCE_DATE_EPOCH=1800000000 XDG_CACHE_HOME=$w/first
mkdir -m700 "$XDG_CACHE_HOME"
taskset -c 8 python3 -B "$m/pages.py" "$w/pages" --pair --rounds 0 --engine Main "$cli" > "$w/initial.csv"
taskset -c 8 python3 -B "$d/paired.py" "$w/environment" "$w/pages" "$w/full" \
    "$cli" "$cli" all 12 env >"$w/environment.csv"
python3 -B "$d/paired.py" "$w/environment.csv"

cp -a "$w/full" "$w/pages-off"
sed -i '/^mimalloc = /s/optional = true/features = ["no_thp"], optional = true/' "$w/pages-off/crates/yu-core/Cargo.toml"
bash "$m/build.sh" "$w" pages-off
taskset -c 2 python3 -B "$d/paired.py" "$w/flag" "$w/pages" "$w/full" \
    "$cli" "$w/pages-off-plain/yuami" all 12 binary >"$w/flag.csv"
python3 -B "$d/paired.py" "$w/flag.csv"
