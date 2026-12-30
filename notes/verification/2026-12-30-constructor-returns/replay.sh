set -euo pipefail
: "${NUMPY_PYTHON:?absolute path to a Python with NumPy}"
ulimit -s 65536
v=$PWD/notes/verification
d=$v/2026-12-30-constructor-returns
f=$v/2026-12-30-flat-index
g=$v/2026-12-30-indexed-sums
c=$v/2026-12-30-record-construction
w=$(bash "$d/versions.sh" "$(mktemp -d)/pair")
echo "$w"
bash "$v/2026-12-30-typesetting-costs/build.sh" "$w" before complete
python3 -B "$g/cases.py" "$w/joined"
python3 -B "$c/cases.py" "$w/ordered"
bash "$v/2026-12-29-word-counts/link.sh" "$g/check.rs" "$w/complete-plain" "$w/check"
for set in joined ordered; do
    "$w/check" "$w/$set"/*.yu >"$w/$set.tsv"
done
taskset -c 4 python3 -B "$f/compare.py" "$w/merged" "$w/before-plain" "$w/complete-plain" \
    "$NUMPY_PYTHON" 16 >"$w/merged.csv"
python3 -B "$f/compare.py" "$w/merged.csv"
