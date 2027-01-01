#!/usr/bin/env bash
# Run the 14 previous cases with the same binaries, reversing feature order.
set -euo pipefail
ulimit -s 65536
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off PYTHONDONTWRITEBYTECODE=1
here=$(realpath "$(dirname "$0")")
prev=$here/../2027-01-01-linear-resume
work=$(realpath "$1")
out=$(realpath "$2")/recheck
mkdir "$out"
for cpu in "$3" "$4"; do
    if [[ $cpu == "$3" ]]; then modes=(jit plain); else modes=(plain jit); fi
    for mode in "${modes[@]}"; do
        a=before b=latest
        if [[ $mode == plain ]]; then a=after b=normal; fi
        dest=$out/$mode-$cpu
        mkdir "$dest"
        pair=$(mktemp -d "$work/again.XXXXXXXX")
        ln -s "$work/$a/run-base" "$pair/run-base"
        ln -s "$work/$b/run-base" "$pair/run-jit"
        ln -s "$work/previous" "$pair/cases"
        /usr/bin/time -o "$dest/meter.tsv" -f 'linear\t%e\t%x' timeout 100 \
            taskset -c "$cpu" python3 -B "$prev/measure.py" "$pair" linear >"$dest/linear.csv"
        python3 -B "$prev/measure.py" "$dest/linear.csv" >"$dest/linear.txt"
    done
done
python3 -B "$here/results.py" "$out" recheck >"$out/results.tsv"
