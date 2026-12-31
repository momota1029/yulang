#!/usr/bin/env bash
set -euo pipefail
here=$(realpath "$(dirname "$0")")
ordered=$here/../2026-12-31-ordered-stores
d=$(realpath "$1")
out=$(realpath "$2")
cpu=$3
shift 3
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off
for kind in "$@"; do
    args=()
    case $kind in
        fresh) script=$here/branches.py; args=(fresh) ;;
        branches) script=$here/branches.py ;;
        peers) script=$d/peers.py ;;
        *)
            bash "$ordered/measure.sh" "$d" "$out" "$cpu" "$kind" >/dev/null
            continue
            ;;
    esac
    /usr/bin/time -a -o "$out/meter.tsv" -f "$kind\t%e\t%x" \
        timeout 150 taskset -c "$cpu" python3 -B "$script" "$d/branches" "${args[@]}" >"$out/$kind.csv"
    python3 -B "$script" "$out/$kind.csv" "${args[@]}" >"$out/$kind.txt"
done
cat "$out/meter.tsv"
