#!/usr/bin/env bash
# One link configuration, CPUs in opposite build order.
set -euo pipefail
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off
here=$(realpath "$(dirname "$0")")
prev=$here/../2027-01-01-vm-paths
place=$here/../2027-01-01-vm-placement
repeat=$here/../2027-01-01-vm-entry/repeated.py
d=$(realpath "$1")
out=$(realpath "$2")
shift 2
for cpu; do
    if [[ $cpu == "$1" ]]; then builds=(jit plain); else builds=(plain jit); fi
    for mode in "${builds[@]}"; do
        a=before b=latest
        if [[ $mode == plain ]]; then a=after b=normal; fi
        dest=$out/timing/$mode-base-$cpu
        bash "$place/pair.sh" "$d" "$dest" "$cpu" "$a/base" "$b/base" first cold main paths warm daily
        dir=$(mktemp -d "$d/repeat.XXXXXXXX")
        ln -s "$d/inputs/repeated" "$dir/repeated"
        ln -s "$d/$a/run-base" "$dir/run-base"
        ln -s "$d/$b/run-base" "$dir/run-jit"
        /usr/bin/time -a -o "$dest/meter.tsv" -f 'repeated\t%e\t%x' timeout 150 \
            taskset -c "$cpu" python3 -B "$repeat" measure "$dir" >"$dest/repeated.csv"
        python3 -B "$repeat" report "$dest/repeated.csv" >"$dest/repeated.txt"
    done
done
python3 -B "$prev/results.py" "$out" >"$out/results.tsv"
python3 -B "$prev/paired.py" "$out" >"$out/paired.tsv"
