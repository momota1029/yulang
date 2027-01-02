#!/usr/bin/env bash
set -euo pipefail
P=$1
cpu=${CPU_MAIN:-4}
dir=$(cd "$(dirname "$0")" && pwd)
export YU_CUT=delta YU_BINDERS=extend
unset YU_CUT_LOG
source notes/verification/2027-01-01-inference-cold/paths.sh
for mode in strict exact split; do
    YU_BOUNDARY=$mode taskset -c "$cpu" timeout 70 "$P/alloc/test" "${files[@]}" "${files[@]}" >"$P/$mode-alloc.csv"
done
timeout 360 python3 -B "$dir/compare.py" "$P" "$cpu" "${CPU_PAIR:-$cpu}"
