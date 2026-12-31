#!/usr/bin/env bash
# Directly compare the two variants on the same CPU as the confirmation runs.
set -euo pipefail
here=$(realpath "$(dirname "$0")")
orig=$here/../2026-12-31-first-vm
d=$(realpath "$1")
out=$(realpath "$2")
cpu=$3
for mode in plain jit; do
    root=$d
    if [[ $mode == plain ]]; then root=$d/plain; fi
    c=$root/side
    folder=$out/$mode
    mkdir -p "$c" "$folder"
    ln -s "$root/run-initial" "$c/run-base"
    ln -s "$root/run-jit" "$c/run-jit"
    for suite in repeated sizes; do
        ln -s "$d/$suite" "$c/$suite"
        script=$here/$suite.py
        /usr/bin/time -o "$folder/meter.tsv" -a -f "$suite\t%e\t%x" \
            timeout 150 taskset -c "$cpu" python3 -B "$script" measure "$c" >"$folder/$suite.csv"
        python3 -B "$script" report "$folder/$suite.csv" >"$folder/$suite.txt"
    done
    # As in the main forward run, this comparison uses the original baseline.
    /usr/bin/time -o "$folder/meter.tsv" -a -f 'main\t%e\t%x' \
        timeout 150 taskset -c "$cpu" python3 -B "$orig/main.py" "$root" >"$folder/main.csv"
    python3 -B "$orig/balance.py" "$folder/main.csv" >"$folder/main.txt"
done
/usr/bin/time -o "$out/meter.tsv" -a -f 'peers\t%e\t%x' \
    timeout 180 taskset -c "$cpu" python3 -B "$here/peers.py" "$d" >"$out/peers.csv"
python3 -B "$here/peers.py" "$out/peers.csv" >"$out/peers.tsv"
