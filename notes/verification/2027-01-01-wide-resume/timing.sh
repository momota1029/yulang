#!/usr/bin/env bash
# Reuse the same interleaved driver and the same 16 everyday controls.
set -euo pipefail
ulimit -s 65536
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off PYTHONDONTWRITEBYTECODE=1
here=$(realpath "$(dirname "$0")")
prev=$here/../2027-01-01-matrix-powers
d=$(realpath "$1")
out=$(realpath "$2")
sed -e "s|^notes = .*|notes = Path('$here').resolve().parent|" \
    -e '/^assert len(cases) == 34/a cases += [p for p in sorted((root / "wide").glob("*.yu")) if not p.stem.startswith("digits")]\nassert len(cases) == 52' \
    -e 's|root / "large/fib1000000.yu"|root / "huge/check_million.yu"|;s/"fib1000000"/"check_million"/' \
    "$prev/measure.py" >"$d/measure.py"
sed -e 's/len(rows) == 205/len(rows) == 313/' -e 's/"fib1000000"/"check_million"/' \
    "$prev/summarize.py" >"$d/summarize.py"
if [[ ${5:-final} == initial ]]; then
    sed -i '/^assert len(cases) == 52/a cases = [p for p in cases if p.stem not in {"grow31", "resume32", "resume91", "resume92", "resume93"}]\nassert len(cases) == 47' "$d/measure.py"
    sed -i 's/len(rows) == 313/len(rows) == 283/' "$d/summarize.py"
fi
for mode in plain jit; do
    for pair in "$3:0" "$4:1"; do
        cpu=${pair%:*}
        taskset -c "$cpu" python3 -B "$d/measure.py" "$d" "$mode" "${pair#*:}" >"$out/$mode-$cpu.csv"
    done
done
python3 -B "$d/summarize.py" "$out" "$d" "$3" "$4" >"$out/results.tsv"
for cpu in "$3" "$4"; do
    taskset -c "$cpu" python3 -B "$prev/other/fib.py" --samples "$out/other-$cpu.tsv" >"$out/summary-$cpu.tsv"
done
