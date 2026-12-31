#!/usr/bin/env bash
set -euo pipefail
here=$(realpath "$(dirname "$0")")
notes=$here/..
d=$(realpath "$1")
out=$(realpath "$2")
cpu=$3
shift 3
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off
for kind in "$@"; do
    case $kind in
        daily)
            bash "$notes/2026-12-31-tree-updates/measure.sh" "$d" "$out" "$cpu" daily >/dev/null
            continue
            ;;
        pairs)
            job=( "$notes/2026-12-31-branch-rows/compare.py" )
            path=$d/pairs
            ;;
        cold|recheck)
            job=( "$here/inputs.py" cold )
            path=$d
            ;;
        warm|repeat)
            job=( "$here/inputs.py" warm )
            path=$d
            ;;
        *) echo "unknown job $kind" >&2; exit 2 ;;
    esac
    /usr/bin/time -a -o "$out/meter.tsv" -f "$kind\t%e\t%x" \
        timeout 150 taskset -c "$cpu" python3 -B "${job[@]}" "$path" >"$out/$kind.csv"
    python3 -B "${job[@]}" "$out/$kind.csv" >"$out/$kind.txt"
done
cat "$out/meter.tsv"
