#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off PYTHONDONTWRITEBYTECODE=1
ulimit -s 65536
here=$(realpath "$(dirname "$0")")
d=$(realpath "$1")
out=$(realpath "$2")
groups=(linear daily)
# Independent cores, opposite build order.
measure_cpu() {
    local cpu=$1
    shift
    for mode in "$@"; do
        a=before b=latest
        if [[ $mode == plain ]]; then a=after b=normal; fi
        dest=$out/$mode-$cpu
        mkdir "$dest"
        pair=$(mktemp -d "$d/bench.XXXXXXXX")
        ln -s "$d/$a/run-base" "$pair/run-base"
        ln -s "$d/$b/run-base" "$pair/run-jit"
        ln -s "$d/cases" "$pair/cases"
        ln -s "$d/inputs/control" "$pair/control"
        for group in "${groups[@]}";do
            /usr/bin/time -a -o "$dest/meter.tsv" -f "$group\t%e\t%x" timeout 260 \
                taskset -c "$cpu" python3 -B "$here/measure.py" "$pair" "$group" >"$dest/$group.csv"
            python3 -B "$here/measure.py" "$dest/$group.csv" >"$dest/$group.txt"
        done
    done
}

test "$3" != "$4"
measure_cpu "$3" plain jit &
first=$!
measure_cpu "$4" jit plain &
second=$!
status=0
wait "$first" || status=$?
wait "$second" || status=$?
exit "$status"
