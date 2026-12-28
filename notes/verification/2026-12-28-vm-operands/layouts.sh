# Compare saved libraries from the four VM preparations.
set -euo pipefail
ulimit -s 65536
p=$(realpath notes/verification/2026-12-28-body-storage)
w=$(realpath "${1:?workspace printed by measure.sh}")
target=${2:-$w/target}
source_root=${3:-$w/before}
export YULANG_CACHE=off YUAMI_CACHE=off YUMARK_FONTS="${4:-$w/fonts}"
source "$p/workers.sh"
m=$(realpath notes/verification/2026-12-28-vm-operands)
for v in before slim live pair; do
    args=(--edition 2024 -C opt-level=3 "$h/run.rs" "${deps[@]}" --extern "yu_core=$w/lib$v.rlib")
    rustc "${args[@]}" -o "$h/$v-run"
    rustc "${args[@]}" --cfg count -o "$h/$v-heap"
done
cd "$source_root"
for name in run-0 run-1 heap-0; do
    /usr/bin/time -o "$w/meter.tsv" -a -f "$name\t%e\t%x" timeout 210 taskset -c 8 \
        python3 -B "$m/layouts.py" "$h" "$YUMARK_FONTS/latinmodern-math.otf" "${name%-*}" "${name#*-}" \
        > "$w/layout-$name.jsonl"
done
