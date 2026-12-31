#!/usr/bin/env bash
set -euo pipefail
here=$(realpath "$(dirname "$0")")
d=$(realpath "$1")
out=$(realpath "$2")
cpu=$3
export YUAMI_CACHE=off YULANG_CACHE=off LC_ALL=C
for mode in jit plain; do
    root=$d
    if [[ $mode == plain ]]; then root=$d/plain; fi
    dest=$out/$mode
    /usr/bin/time -o "$dest/meter.tsv" -a -f 'ranges\t%e\t%x' timeout 120 taskset -c "$cpu" \
        python3 -B "$here/ranges.py" measure "$root" >"$dest/ranges.csv"
    python3 -B "$here/ranges.py" report "$dest/ranges.csv" |tee "$dest/ranges.txt"
done
