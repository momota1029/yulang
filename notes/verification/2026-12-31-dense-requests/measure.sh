#!/usr/bin/env bash
set -euo pipefail
here=$(realpath "$(dirname "$0")")
resumed=$here/../2026-12-31-resumed-loops
d=$(realpath "$1")
out=$(realpath "$2")
cpu=$3
shift 3
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off
for kind in "$@"; do
    case $kind in
        dense) job=( "$here/dense.py" warm ) ;;
        first) job=( "$here/dense.py" cold ) ;;
        peers) job=( "$d/dense/peers.py" ) ;;
        *)
            bash "$resumed/measure.sh" "$d" "$out" "$cpu" "$kind" >/dev/null
            continue
            ;;
    esac
    /usr/bin/time -a -o "$out/meter.tsv" -f "$kind\t%e\t%x" \
        timeout 150 taskset -c "$cpu" python3 -B "${job[@]}" "$d/dense" >"$out/$kind.csv"
    python3 -B "${job[@]}" "$out/$kind.csv" >"$out/$kind.txt"
done
cat "$out/meter.tsv"
