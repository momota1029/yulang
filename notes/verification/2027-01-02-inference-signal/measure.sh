#!/usr/bin/env bash
set -euo pipefail
P=$1
cpu=${CPU_MAIN:-4}
dir=$(cd "$(dirname "$0")" && pwd)
export YU_CUT=delta
unset YU_CUT_LOG
source notes/verification/2027-01-01-inference-cold/paths.sh
for mode in plain notify memo both; do
    YU_SIGNAL=$mode taskset -c "$cpu" timeout 65 "$P/alloc/test" "${files[@]}" "${files[@]}" >"$P/$mode-alloc.csv"
done
timeout 260 python3 -B "$dir/stats.py" "$P" "$cpu"
