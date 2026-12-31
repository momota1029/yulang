#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off
here=$(realpath "$(dirname "$0")")
root=$(realpath "$1")
out=$(realpath "$2")
cpu=$3
shift 3
for job in "$@"; do
    case $job in
        paths) mode=warm ;;
        first) mode=cold ;;
        *)
            bash "$here/../2026-12-31-dense-requests/measure.sh" "$root" "$out" "$cpu" "$job" >/dev/null
            continue
            ;;
    esac
    /usr/bin/time -a -o "$out/meter.tsv" -f "$job\t%e\t%x" \
        timeout 160 taskset -c "$cpu" python3 -B "$here/paths.py" "$mode" "$root/paths" >"$out/$job.csv"
    python3 -B "$here/paths.py" "$mode" "$out/$job.csv" >"$out/$job.txt"
done
cat "$out/meter.tsv"
