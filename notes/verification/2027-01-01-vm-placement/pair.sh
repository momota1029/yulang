#!/usr/bin/env bash
# left and right each give the build directory and the link label.
set -euo pipefail
here=$(realpath "$(dirname "$0")")
dispatch=$here/../2026-12-31-portable-dispatch
orig=$here/../2026-12-31-first-vm
d=$(realpath "$1")
out=$2
cpu=$3
left=$4
right=$5
shift 5
mkdir -p "$out"
dir=$(mktemp -d "$d/pair.XXXXXXXX")
mkdir "$dir/paths"
for name in cases control repeated; do ln -s "$d/inputs/$name" "$dir/$name"; done
ln -s "$d/inputs/paths" "$dir/paths/cases"
for end in base jit; do
    leg=$left
    if [[ $end == jit ]]; then leg=$right; fi
    for prefix in run-cold run; do
        ln -s "$d/${leg%/*}/$prefix-${leg##*/}" "$dir/$prefix-$end"
        ln -s "$dir/$prefix-$end" "$dir/paths/$prefix-$end"
    done
done
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off
for job; do
    unset VM_DIRECT
    case $job in
        main)
            /usr/bin/time -a -o "$out/meter.tsv" -f 'main\t%e\t%x' \
                timeout 150 taskset -c "$cpu" python3 -B "$orig/main.py" "$dir" >"$out/main.csv"
            ;;
        direct)
            export VM_DIRECT=1
            /usr/bin/time -a -o "$out/meter.tsv" -f 'direct\t%e\t%x' timeout 150 \
                taskset -c "$cpu" python3 -B "$dispatch/paths.py" cold "$dir/paths" >"$out/direct.csv"
            ;;
        *) bash "$dispatch/measure.sh" "$dir" "$out" "$cpu" "$job" >/dev/null ;;
    esac
    case $job in
        first|cold|main|direct)
            python3 -B "$orig/balance.py" "$out/$job.csv" >"$out/$job.txt" ;;
    esac
    echo "$out $job" "$(grep -E '^geomean_speedup|^session_geo' "$out/$job.txt")"
done
