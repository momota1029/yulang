#!/usr/bin/env bash
set -euo pipefail
export YUAMI_CACHE=off YULANG_CACHE=off LC_ALL=C
here=$(realpath "$(dirname "$0")")
prior=$here/../2026-12-31-portable-dispatch
d=$(realpath "$1")
out=$(realpath "$2")
cpu=$3
passes=(forward reverse)
if [[ ${4:-} == forward ]]; then passes=(forward); fi
for pass in "${passes[@]}"; do
    modes=(jit plain)
    jobs=(first cold paths warm daily)
    if [[ $pass == reverse ]]; then modes=(plain jit); jobs=(daily warm paths cold first); fi
    for mode in "${modes[@]}"; do
        root=$d
        if [[ $mode == plain ]]; then root=$d/plain; fi
        folder="$out/$mode/$pass"
        mkdir -p "$folder"
        bash "$prior/measure.sh" "$root" "$folder" "$cpu" "${jobs[@]}"
        for job in first cold; do
            python3 -B "$here/balance.py" "$folder/$job.csv" >"$folder/$job-balanced.txt"
        done
        if [[ $pass == forward ]]; then
            /usr/bin/time -o "$folder/meter.tsv" -a -f 'main\t%e\t%x' timeout 150 taskset -c "$cpu" \
                python3 -B "$here/main.py" "$root" >"$folder/main.csv"
            python3 -B "$here/balance.py" "$folder/main.csv" >"$folder/main.txt"
        fi
        awk '/^geomean_speedup|^session_geo/ {print FILENAME,$0}' "$folder/"*.txt
    done
done
