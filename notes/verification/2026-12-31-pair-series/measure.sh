#!/usr/bin/env bash
# The intermediate build isolates the representation from the timing of SSA
# lowering. The second final comparison rechecks cold and common paths.
set -euo pipefail
ulimit -s 65536
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off
here=$(realpath "$(dirname "$0")")
notes=$here/..
prior=$notes/2026-12-31-pair-traversals
prev=$notes/2026-12-31-branch-rows
d=$(realpath "$1")
out=$(realpath "$2")
cpu=$3
stage=$4

if [[ $stage == compact ]]; then
    mkdir "$d/intermediate"
    for k in cases control run-base run-cold-base run-cold-ocaml; do
        ln -s "$d/$k" "$d/intermediate/"
    done
    for prefix in run run-cold; do
        ln -s "$d/$prefix-compact" "$d/intermediate/$prefix-jit"
    done
    d=$d/intermediate
fi
compare() {
    local label=$1 script=$2 dir=$3
    /usr/bin/time -a -o "$out/meter.tsv" -f "$label\t%e\t%x" timeout 150 \
        taskset -c "$cpu" python3 -B "$script" "$dir" >"$out/$label.csv"
    python3 -B "$script" "$out/$label.csv" >"$out/$label.txt"
}
compare cold "$prev/compare.py" "$d"
if [[ $stage != compact ]]; then
    compare warm "$prior/compare.py" "$d"
fi
if [[ $stage == final ]]; then
    for group in extra rows branches; do ln -s "$d/run-base" "$d/run-jit" "$d/$group/"; done
    compare branches "$prev/branches.py" "$d/branches"
    compare rows "$notes/2026-12-31-first-traversal/rows.py" "$d/rows"
    compare paths "$prior/paths.py" "$d/extra"
fi
bash "$notes/2026-12-31-tree-updates/measure.sh" "$d" "$out" "$cpu" daily >/dev/null
rg '^ns geomean ' "$out/cold.txt"
rg '^bfs |^session_geomean' "$out/daily.txt"
