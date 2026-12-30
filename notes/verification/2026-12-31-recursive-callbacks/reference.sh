#!/usr/bin/env bash
# Repeat each interpreter three times, reversing order in the middle.
set -euo pipefail
here=$(realpath "$(dirname "$0")")
d=$1
cpu=$2
printf 'engine\tsession\tcase\tgroup\trun\telapsed_ns\n' >"$d/reference.tsv"
for session in 0 1 2; do
    engines=(python node)
    if [[ $session == 1 ]]; then engines=(node python); fi
    for engine in "${engines[@]}"; do
        case "$engine" in
            python) cmd=(python3 -B "$here/reference.py") ;;
            node) cmd=(node "$here/reference.cjs") ;;
        esac
        taskset -c "$cpu" "${cmd[@]}" "$d/cases" |
            awk -v engine="$engine" -v s="$session" 'BEGIN {OFS="\t"} {print engine,s,$0}' \
            >>"$d/reference.tsv"
    done
done
python3 -B - "$d/reference.tsv" >"$d/reference.txt" <<'PY'
import csv, sys
from statistics import median
from collections import defaultdict
groups = defaultdict(list)
with open(sys.argv[1]) as f:
    for row in csv.DictReader(f, delimiter="\t"):
        groups[row["engine"], row["case"], int(row["session"]), int(row["group"])].append(int(row["elapsed_ns"]))
assert len(groups) == 2*3*3*6
assert all(len(group) == 16 and min(group) > 0 for group in groups.values())
print("engine case ms min_ms max_ms")
for engine, case in sorted({(engine, case) for engine, case, _, _ in groups}):
    times = [median(median(groups[engine, case, s, i]) for i in range(6))/1e6 for s in range(3)]
    print(engine, case, *(round(t, 6) for t in (median(times), min(times), max(times))))
PY
