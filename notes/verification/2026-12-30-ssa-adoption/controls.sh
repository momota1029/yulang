#!/usr/bin/env bash
set -euo pipefail
ulimit -s 65536
here=$(realpath "$(dirname "$0")")
prior=$here/../2026-12-30-ssa
d=$1
cpu=$2
checks=()
for label in base plain before jit; do checks+=("$label=$d/run-$label"); done
taskset -c "$cpu" python3 -B "$prior/controls.py" "$d/control" "$prior/daily.csv" \
    "${checks[@]}" >"$d/controls.csv"
python3 -B "$prior/controls.py" "$d/controls.csv" >"$d/controls.txt"
