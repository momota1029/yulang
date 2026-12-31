#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off
here=$(realpath "$(dirname "$0")")
notes=$here/..
d=$(realpath "$1")
out=$(realpath "$2")
cpu=$3
shift 3
for job in "$@"; do
    script=$here/trees.py
    if [[ $job == daily ]]; then script=$notes/2026-12-31-recursive-code/measure.py; fi
    if [[ $job == peers ]]; then
        peers=$notes/2026-12-31-call-windows
        echo 'engine,case,session,round,ns' >"$out/peers.csv"
        for session in 0 1 2; do
            for engine in Python Node; do
                cmd=(python3 -B "$peers/peers.py")
                if [[ $engine == Node ]]; then cmd=(node "$peers/peers.cjs"); fi
                /usr/bin/time -o "$out/meter.tsv" -a -f "$engine-$session\t%e\t%x" \
                    timeout 45 taskset -c "$cpu" "${cmd[@]}" "$session" >>"$out/peers.csv"
            done
        done
        python3 -B "$peers/peers.py" "$out/peers.csv" >"$out/peers.txt"
    else
        /usr/bin/time -o "$out/meter.tsv" -a -f "$job\t%e\t%x" \
            timeout 160 taskset -c "$cpu" python3 -B "$script" "$d" "$job" >"$out/$job.csv"
        python3 -B "$script" "$out/$job.csv" "$job" >"$out/$job.txt"
    fi
    head -15 "$out/$job.txt"
done
