#!/usr/bin/env bash
set -euo pipefail
P=$1
cpu=${CPU_MAIN:-4}
dir=$(cd "$(dirname "$0")" && pwd)
unset YU_CUT_LOG
source notes/verification/2027-01-01-inference-cold/paths.sh
for mode in base before after; do
    binary=before
    choice=delta
    if [[ $mode == base ]]; then choice=base; fi
    if [[ $mode == after ]]; then binary=after; fi
    YU_CUT=$choice taskset -c "$cpu" timeout 70 "$P/alloc/$binary" "${files[@]}" "${files[@]}" >"$P/$mode-alloc.csv"
done
YU_CUT=delta timeout 265 python3 -B "$dir/stats.py" "$P" "$cpu"
