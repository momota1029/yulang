#!/usr/bin/env bash
set -euo pipefail
P=$1
cpu=${CPU_MAIN:-4}
dir=$(cd "$(dirname "$0")" && pwd)
export YU_CUT=delta
unset YU_CUT_LOG
source notes/verification/2027-01-01-inference-cold/paths.sh
for mode in plain gate extend; do
    YU_BINDERS=$mode taskset -c "$cpu" timeout 70 "$P/alloc/test" "${files[@]}" "${files[@]}" >"$P/$mode-alloc.csv"
done
timeout 300 python3 -B "$dir/compare.py" "$P" "$cpu"
