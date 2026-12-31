#!/usr/bin/env bash
# Run all pairs on one core, then repeat the short sets on a second one.
set -euo pipefail
here=$(realpath "$(dirname "$0")")
orig=$here/../2026-12-31-first-vm
grow=$here/../2027-01-01-portable-loop
d=$(realpath "$1")
out=$(realpath "$2")
cpu=$3
other=$4
for mode in jit plain; do
    root=$d
    if [[ $mode == plain ]]; then root=$d/plain; fi
    mkdir -p "$out/$mode"
    for suite in repeated ranges; do
        script=$here/repeated.py
        if [[ $suite == ranges ]]; then script=$orig/ranges.py; fi
        file=$out/$mode/$suite
        /usr/bin/time -o "$out/$mode/meter.tsv" -a -f "$suite\t%e\t%x" \
            timeout 150 taskset -c "$cpu" python3 -B "$script" measure "$root" >"$file.csv"
        python3 -B "$script" report "$file.csv" >"$file.txt"
        cat "$file.txt"
    done
done
bash "$orig/compare.sh" "$d" "$out" "$cpu"
bash "$grow/confirm.sh" "$d" "$out" "$other"
python3 -B "$orig/summary.py" "$out" >"$out/summary.tsv"
