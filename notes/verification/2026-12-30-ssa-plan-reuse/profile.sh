#!/usr/bin/env bash
# Optional Linux user-space sampling after replay.sh.
set -euo pipefail
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off
ulimit -s 65536
d=$1
cpu=$2
shift 2
for case in "$@"; do
    case "$case" in
        stop) n=3000 ;;
        reply) n=1200 ;;
        product) n=900 ;;
        *) exit 2 ;;
    esac
    taskset -c "$cpu" perf record -q -e cpu-clock:u -F 1999 -o "$d/$case.perf" -- \
        "$d/bench-new-plain" "$d/compare/$case.yu" "$n" >"$d/$case.tsv"
    perf report --stdio -n --no-children --percent-limit 0.45 -i "$d/$case.perf" >"$d/$case.report"
done
