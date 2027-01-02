#!/usr/bin/env bash
set -euo pipefail
p=$1
dir=$(cd "$(dirname "$0")" && pwd)
cpu=${CPU_MAIN:-10}
export YU_CUT=delta YU_BINDERS=extend YU_BOUNDARY=split
unset WATCH YU_CUT_LOG YU_LIFETIME
source notes/verification/2027-01-01-inference-cold/paths.sh
case ${2:-all} in
    all|check)
        cmp "$p/base.check" "$p/test.check"
        YU_CUT_LOG=1 timeout 120 "$p/meter/test" --check >"$p/profile.check" 2>"$p/check.log"
        cmp "$p/base.check" "$p/profile.check"
        (cd "$p"; sha256sum base.check >checks.txt; grep -E '^(cut|guard|case|done|skip)( |$)' check.log | sha256sum | sed 's/  -$/  split.check.decisions/' >>checks.txt)
        grep -Fxf "$p/checks.txt" "$dir/../2027-01-02-inference-boundary/checks.txt" | cmp - "$p/checks.txt"
        ;;
esac
case ${2:-all} in
    all|control)
        taskset -c "$cpu" timeout 70 "$p/control/alloc/base" "${files[@]}" >"$p/control.csv"
        ;;
esac
case ${2:-all} in
    all|memory)
        WATCH=1 taskset -c "$cpu" timeout 110 "$p/alloc/test" "${files[@]}" >"$p/watch.csv"
        taskset -c "$cpu" timeout 150 "$p/alloc/test" "${files[@]}" >"$p/memory.csv"
        ;;
esac
case ${2:-all} in
    all|threads)
        taskset -c "$cpu" timeout 150 "$p/threads/test" "${files[@]}" >"$p/threads.csv"
        ;;
esac
case ${2:-all} in
    all|profile)
        timeout 260 python3 -B "$dir/compare.py" "$p" "$cpu"
        ;;
esac
