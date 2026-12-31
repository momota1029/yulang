#!/usr/bin/env bash
set -euo pipefail
here=$(realpath "$(dirname "$0")")
dense=$here/../2026-12-31-dense-requests
d=$(realpath "$1")
out=$(realpath "$2")
cpu=$3
shift 3
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off
for job in "$@";do
    if [[ $job == reentry ]]; then
        /usr/bin/time -a -o "$out/meter.tsv" -f "$job\t%e\t%x" \
            timeout 160 taskset -c "$cpu" python3 -B "$here/reentry.py" warm "$d/reentry" >"$out/reentry.csv"
        python3 -B "$here/reentry.py" warm "$out/reentry.csv" >"$out/reentry.txt"
    else
        bash "$dense/measure.sh" "$d" "$out" "$cpu" "$job" >/dev/null
    fi
done
cat "$out/meter.tsv"
