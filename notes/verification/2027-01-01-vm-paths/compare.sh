#!/usr/bin/env bash
# Run at most two CPU selections in sequence. Keep the CLI tests separate.
set -euo pipefail
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off
here=$(realpath "$(dirname "$0")")
place=$here/../2027-01-01-vm-placement
repeat=$here/../2027-01-01-vm-entry/repeated.py
d=$(realpath "$1")
timing=$2
shift 2
for cpu; do
    if [[ $cpu == "$1" ]]; then
        links=(base full)
        builds=(jit plain)
    else
        links=(full base)
        builds=(plain jit)
    fi
    # One CPU selects the comparison of two intermediate implementations.
    if [[ $# == 1 ]]; then
        links=(base)
    fi
    for link in "${links[@]}"; do
        for mode in "${builds[@]}"; do
            a=before b=latest
            if [[ $mode == plain ]]; then a=after b=normal; fi
            out=$timing/$mode-$link-$cpu
            bash "$place/pair.sh" "$d" "$out" "$cpu" "$a/$link" "$b/$link" first cold main paths warm daily
            dir=$(mktemp -d "$d/repeat.XXXXXXXX")
            ln -s "$d/inputs/repeated" "$dir/repeated"
            ln -s "$d/$a/run-$link" "$dir/run-base"
            ln -s "$d/$b/run-$link" "$dir/run-jit"
            /usr/bin/time -a -o "$out/meter.tsv" -f 'repeated\t%e\t%x' timeout 150 \
                taskset -c "$cpu" python3 -B "$repeat" measure "$dir" >"$out/repeated.csv"
            python3 -B "$repeat" report "$out/repeated.csv" >"$out/repeated.txt"
        done
    done
done
