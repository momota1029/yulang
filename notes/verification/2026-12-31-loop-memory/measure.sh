#!/usr/bin/env bash
set -euo pipefail
here=$(realpath "$(dirname "$0")")
notes=$here/..
d=$(realpath "$1")
out=$(realpath "$2")
cpu=$3
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off
run_case() {
    local kind=$1
    shift
    /usr/bin/time -a -o "$out/meter.tsv" -f "$kind\t%e\t%x" \
        timeout 160 taskset -c "$cpu" python3 -B "$@" "$d" >"$out/$kind.csv"
    python3 -B "$@" "$out/$kind.csv" >"$out/$kind.txt"
}
run_case cold "$here/cases.py" cold
run_case warm "$here/cases.py" warm
run_case peers "$here/peers.py"
bash "$notes/2026-12-31-tree-updates/measure.sh" "$d" "$out" "$cpu" daily >/dev/null
if [[ ${4:-final} != first ]]; then exit 0; fi
compare=$notes/2026-12-31-branch-rows/compare.py
/usr/bin/time -a -o "$out/meter.tsv" -f 'pairs\t%e\t%x' \
    timeout 160 taskset -c "$cpu" python3 -B "$compare" "$d/pairs" >"$out/pairs.csv"
python3 -B "$compare" "$out/pairs.csv" >"$out/pairs.txt"
run_case repeat "$here/cases.py" warm
run_case recheck "$here/cases.py" cold
