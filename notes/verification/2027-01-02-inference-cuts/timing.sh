#!/usr/bin/env bash
set -euo pipefail
P=$1
cpu=${CPU_MAIN:-4}
unset YU_CUT_LOG
# Use the allocation runs for one untimed pass through the corpus per mode.
# Both use the archive with probes. Timed base uses the original library.
unset YU_CUT
N=notes/verification
python3 -B "$N/2027-01-01-inference-reuse/allocation.py" "$P"
python3 -B "$P/alloc/compare.py" --link "$P/build/release" "$P/alloc/test"
source "$N/2027-01-01-inference-cold/paths.sh"
for mode in base guard; do
    YU_CUT=$mode taskset -c "$cpu" timeout 90 "$P/alloc/test" "${files[@]}" "${files[@]}" >"$P/$mode-alloc.csv"
done
for pair in 1 2 3; do
    modes=(base guard)
    if (( pair % 2 == 0 )); then modes=(guard base); fi
    for mode in "${modes[@]}"; do
        binary="$P/bench/test"
        if [[ $mode == base ]]; then binary="$P/bench/base"; fi
        name="$P/$mode$pair"
        YU_CUT=$mode /usr/bin/time -f "%M %e" -o "$name.mem" taskset -c "$cpu" timeout 90 "$binary" --sample >"$name.out" 2>"$name.err"
        printf '%s %d ' "$mode" "$pair"
        cat "$name.mem"
    done
done
