#!/usr/bin/env bash
# Run a second core on the same short programs before and after warmup.
set -euo pipefail
d=$(realpath "$1")
out=$(realpath "$2")
cpu=$3
notes=$(realpath "$(dirname "$0")/..")
dispatch=$notes/2026-12-31-portable-dispatch
orig=$notes/2026-12-31-first-vm
for mode in plain jit; do
    root=$d
    if [[ $mode == plain ]]; then root=$d/plain; fi
    dir=$out/confirm/$mode
    mkdir -p "$dir"
    bash "$dispatch/measure.sh" "$root" "$dir" "$cpu" first paths
    python3 -B "$orig/balance.py" "$dir/first.csv" >"$dir/first-balanced.txt"
    grep -hE '^(geomean_speedup|session_geomean_speedups)' "$dir/first-balanced.txt" "$dir/paths.txt"
done
