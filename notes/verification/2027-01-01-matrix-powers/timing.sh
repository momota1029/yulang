#!/usr/bin/env bash
set -euo pipefail
ulimit -s 65536
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off PYTHONDONTWRITEBYTECODE=1
here=$(realpath "$(dirname "$0")")
d=$(realpath "$1")
out=$(realpath "$2")
for mode in plain jit; do
    for pair in "$3:0" "$4:1"; do
        cpu=${pair%:*}
        taskset -c "$cpu" python3 -B "$here/measure.py" "$d" "$mode" "${pair#*:}" >"$out/$mode-$cpu.csv"
    done
done
python3 -B "$here/summarize.py" "$out" "$d" "$3" "$4" >"$out/results.tsv"
test "${5:-all}" != yuami || exit 0
for cpu in "$3" "$4"; do
    taskset -c "$cpu" python3 -B "$here/other/fib.py" --samples "$out/other-$cpu.tsv" >"$out/summary-$cpu.tsv"
done
