# Call from the project root with the build directory produced by measure.sh.
set -euo pipefail
ulimit -s 65536
w=$(realpath "${1:?workspace}")
source_root=$(realpath "${2:-$w/before}")
target=$(realpath "${3:-$w/target}")
export YUMARK_FONTS=$(realpath "${4:-$w/fonts}")
export YUAMI_CACHE=off YULANG_CACHE=off
p=$(realpath notes/verification/2026-12-28-body-storage)
v=$(dirname "$(realpath "$0")")
source "$p/workers.sh"
for side in before after; do
    for mode in heap time; do
        opts=()
        if [[ $mode == heap ]]; then opts+=(--cfg count); fi
        rustc --edition 2024 -C opt-level=3 "$v/preview.rs" "${deps[@]}" \
            --extern "yu_core=$w/lib$side.rlib" "${opts[@]}" -o "$w/$side-$mode"
    done
done
cd "$source_root"
for run in heap-0 time-0 time-1; do
    /usr/bin/time -o "$w/meter.tsv" -a -f "preview-$run\t%e\t%x" timeout 300 taskset -c 8 \
        python3 -B "$v/pair.py" "$w" "$source_root" "$YUMARK_FONTS" "${run%-*}" "${run#*-}" \
        > "$w/$run.jsonl"
done
