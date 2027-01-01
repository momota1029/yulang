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
    -e '/^assert len(cases) == 34/a cases += [p for p in sorted((root / "extra").glob("*.yu")) if not p.stem.startswith("digits")]\nassert len(cases) == 43' \
    -e 's/engines = .* else list(jobs)/engines = list(jobs)/' \
    "$prev/measure.py" >"$d/measure.py"
sed -e 's/len(rows) == 205/len(rows) == 260/' \
    -e '/if not old:/,/continue$/d' \
    -e 's/len(new) == 3/len(new) == (1 if name == "fib1000000" else 3)/' \
    "$prev/summarize.py" >"$d/summarize.py"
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
