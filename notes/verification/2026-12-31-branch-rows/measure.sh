#!/usr/bin/env bash
# Keep the same CPU for each pair, including the initial OCaml comparison.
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
run_comparison cold "$here/compare.py" "$d"
run_comparison warm "$prior/compare.py" "$d"
run_comparison branches "$here/branches.py" "$d/branches"
run_comparison rows "$here/../2026-12-31-first-traversal/rows.py" "$d/rows"
if [[ ${4:-} != recheck ]]; then
    run_comparison paths "$prior/paths.py" "$d/extra"
fi
bash "$prior/../2026-12-31-tree-updates/measure.sh" "$d" "$out" "$cpu" daily
