# Use the command checks of the VM experiment. Prepare the glyph table
# outside the timed interval for both input representations.
set -euo pipefail
ulimit -s 65536
p=$(realpath notes/verification/2026-12-28-body-storage)
n=$(realpath notes/verification/2026-12-28-print-fields)
w=$(realpath "${1:?workspace with release libraries}")
target=${2:-$w/target}
source_root=${3:-$w/before}
export YUAMI_CACHE=off YULANG_CACHE=off YUMARK_FONTS="${4:-$w/fonts}"
source "$p/workers.sh"
python3 -B "$n/worker.py" "$h"
for v in before packed native lazy; do
    worker=run
    if [[ $v == native || $v == lazy ]]; then worker=metrics; fi
    args=(--edition 2024 -C opt-level=3 "$h/$worker.rs" "${deps[@]}" --extern "yu_core=$w/lib$v.rlib")
    rustc "${args[@]}" -o "$h/$v-run"
    rustc "${args[@]}" --cfg count -o "$h/$v-heap"
done
cd "$source_root"
for name in heap-0 run-0 run-1; do
    /usr/bin/time -o "$w/meter.tsv" -a -f "$name\t%e\t%x" timeout 320 taskset -c 8 \
        python3 -B "$n/times.py" "$h" "$YUMARK_FONTS/latinmodern-math.otf" "${name%-*}" "${name#*-}" \
        > "$w/layout-$name.jsonl"
done
