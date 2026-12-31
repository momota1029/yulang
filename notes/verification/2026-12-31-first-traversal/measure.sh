#!/usr/bin/env bash
# Pass an idle Linux CPU shared by the alternating workers.
set -euo pipefail
ulimit -s 65536
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off
here=$(realpath "$(dirname "$0")")
prior=$here/../2026-12-31-pair-traversals
d=$(realpath "$1")
out=$(realpath "$2")
cpu=$3

run_comparison() {
    local name=$1 script=$2 root=$3
    /usr/bin/time -a -o "$out/meter.tsv" -f "$name\t%e\t%x" timeout 160 taskset -c "$cpu" \
        python3 -B "$script" "$root" >"$out/$name.csv"
    python3 -B "$script" "$out/$name.csv" >"$out/$name.txt"
}
run_comparison cold "$here/cold.py" "$d"
run_comparison warm "$prior/compare.py" "$d"
run_comparison rows "$here/rows.py" "$d/rows"
run_comparison paths "$prior/paths.py" "$d/extra"
bash "$prior/../2026-12-31-tree-updates/measure.sh" "$d" "$out" "$cpu" daily
