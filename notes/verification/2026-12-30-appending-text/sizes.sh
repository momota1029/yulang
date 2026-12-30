#!/usr/bin/env bash
set -euo pipefail
src=$(realpath "$1")
mkdir "$2"
out=$(realpath "$2")
before=$(realpath "$3")
after=$(realpath "$4")
cpu=$5
daily=$(dirname "$0")/../2026-12-30-everyday/daily.py
ulimit -s 65536
for n in 1000 3000 12000; do
    root=$out/$n
    mkdir -p "$root/ev"
    for name in concat.yu e.py e.js; do
        sed "s/3000/$n/g" "$src/ev/$name" >"$root/ev/$name"
    done
    taskset -c "$cpu" python3 -B "$daily" "$root" 12 concat base="$before/yuami" after="$after/yuami" >"$out/$n.csv"
    python3 -B "$daily" "$out/$n.csv" >"$out/$n.txt"
    echo "$n"
    grep '^concat ' "$out/$n.txt"
done
