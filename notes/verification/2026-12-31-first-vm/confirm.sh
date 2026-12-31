#!/usr/bin/env bash
# The main timing uses CPU 6. Check a second core with the same releases.
set -euo pipefail
export YUAMI_CACHE=off YULANG_CACHE=off LC_ALL=C
here=$(realpath "$(dirname "$0")")
d=$(realpath "$1")
mkdir "$2"
out=$(realpath "$2")
cpu=$3
for mode in plain jit; do
    root=$d
    if [[ $mode == plain ]]; then root=$d/plain; fi
    folder="$out/$mode"
    mkdir "$folder"
    bash "$here/../2026-12-31-portable-dispatch/measure.sh" "$root" "$folder" "$cpu" first warm daily
    python3 -B "$here/balance.py" "$folder/first.csv" >"$folder/first-balanced.txt"
    /usr/bin/time -o "$folder/meter.tsv" -a -f 'main\t%e\t%x' timeout 150 taskset -c "$cpu" \
        python3 -B "$here/main.py" "$root" >"$folder/main.csv"
    python3 -B "$here/balance.py" "$folder/main.csv" >"$folder/main.txt"
done
