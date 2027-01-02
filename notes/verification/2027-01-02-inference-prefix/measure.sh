#!/usr/bin/env bash
set -euo pipefail
P=$1
cpu=${CPU_MAIN:-4}
dir=$(cd "$(dirname "$0")" && pwd)
unset YU_CUT YU_CUT_LOG
N=notes/verification
mkdir "$P/single"
cp "$N/2026-12-31-propagation/compare.py" "$P/single/"
python3 -B "$N/2027-01-02-inference-ready/worker.py" | python3 -B "$dir/compare.py" flatten >"$P/single/probe.rs"
python3 -B "$P/single/compare.py" --link "$P/build/release" "$P/single/test"
python3 -B "$N/2027-01-01-inference-reuse/allocation.py" "$P"
python3 -B "$P/alloc/compare.py" --link "$P/build/release" "$P/alloc/test"
source "$N/2027-01-01-inference-cold/paths.sh"
for mode in base guard delta; do
    YU_CUT=$mode taskset -c "$cpu" timeout 70 "$P/alloc/test" "${files[@]}" "${files[@]}" >"$P/$mode-alloc.csv"
done
timeout 260 python3 -B "$dir/compare.py" run "$P" "$cpu"
