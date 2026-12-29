set -euo pipefail
: "${YUMARK_FONTS:?absolute font directory}"
ulimit -s 65536
v=$PWD/notes/verification
m=$v/2026-12-30-typesetting-costs
p=$v/2026-12-30-print-images
d=$v/2026-12-30-print-edits
w=$(bash "$d/versions.sh" "$(mktemp -d)/work")
echo "$w"
bash "$m/build.sh" "$w" edits
bash "$p/measure.sh" "$w" edits "$d/edit.py" 12
taskset -c 6 python3 -B "$d/flow.py" "$w/revisions" "$w/edits-plain/yuami" >"$w/revisions.csv"
