#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off
ulimit -s 65536
here=$(realpath "$(dirname "$0")")
trial=$here/../2026-12-30-architecture-trials
callbacks=$here/../2026-12-30-ssa-callbacks
d=$(realpath "$1")
cpu=$2
case "$3" in
    words)
        taskset -c "$cpu" python3 -B "$trial/map/words.py" "$d/words" 3 \
            base="$4/yuami" plain="$5/yuami" >"$d/words.csv"
        python3 -B "$trial/map/words.py" "$d/words.csv" >"$d/words.txt"
        ;;
    paired)
        taskset -c "$cpu" python3 -B "$here/paired.py" "$d" >"$d/paired.csv"
        python3 -B "$here/paired.py" "$d/paired.csv" >"$d/paired.txt"
        ;;
    everyday)
        taskset -c "$cpu" python3 -B "$callbacks/everyday.py" "$d" >"$d/everyday.txt"
        ;;
    daily)
        for suffix in "" -2 -3 -4; do
            taskset -c "$cpu" python3 -B "$here/../2026-12-30-ssa-adoption/interleave.py" \
                "$d" >"$d/interleave$suffix.csv"
        done
        python3 -B "$here/../2026-12-30-ssa-sequences/daily.py" "$d" >"$d/daily.txt"
        ;;
    *) exit 1 ;;
esac
