# After the compare run, link the same workers to the uninstrumented libraries.
set -euo pipefail
ulimit -s 65536
p=$(realpath notes/verification/2026-12-28-body-storage)
w=$(realpath "${1:?workspace printed by measure.sh}")
target=${2:-$w/target}
version=${3:-after}
source_root=${4:-$w/before}
export YULANG_CACHE=off YUAMI_CACHE=off YUMARK_FONTS="${5:-$w/fonts}"
source "$p/workers.sh"
# metrics transitions to the typed API. both starts with it on each side.
if [[ ${7:-} == metrics || ${7:-} == both ]]; then
    python3 -B "$p/../2026-12-28-print-fields/worker.py" "$h"
fi
worker_source() {
    if [[ ${2:-} == both || ( ${2:-} == metrics && $1 != before ) ]]; then
        echo "$h/metrics.rs"
    else
        echo "$h/run.rs"
    fi
}
echo 'task,version,input_bytes,allocs,reallocs,requested_bytes,peak_growth,retained_growth' > "$w/reload.csv"
for v in before "$version"; do
    for file in "$h/run.rs" "$p/compile.rs" "$p/reload.rs"; do
        input=$file
        if [[ $file == "$h/run.rs" ]]; then input=$(worker_source "$v" "${7:-}"); fi
        rustc --edition 2024 -C opt-level=3 "$input" "${deps[@]}" --extern "yu_core=$w/lib$v.rlib" \
            -o "$h/$v-$(basename "$file" .rs)"
    done
    label=after
    if [[ $v == before ]]; then label=before; fi
    /usr/bin/time -o "$w/meter.tsv" -a -f "reload-$v\t%e\t%x" timeout 90 taskset -c 8 \
        "$h/$v-reload" "$label" "$w/paths-before.image" "$w/graphics-before.image" >> "$w/reload.csv"
done
cd "$source_root"
for start in 0 1; do
    flags=()
    if [[ $start == 1 ]]; then flags+=(reverse); fi
    /usr/bin/time -o "$w/meter.tsv" -a -f "paired-$start\t%e\t%x" timeout 300 taskset -c 8 \
        python3 -B "$p/bench.py" "$h" "$version" "$YUMARK_FONTS/latinmodern-math.otf" "${flags[@]}" \
        > "$w/times-$start.jsonl"
done

# Optional allocation check, outside the time trials above.
if [[ ${6:-} == heap ]]; then
    for v in before "$version"; do
        rustc --edition 2024 -C opt-level=3 "$(worker_source "$v" "${7:-}")" "${deps[@]}" \
            --extern "yu_core=$w/lib$v.rlib" --cfg count -o "$h/heap-$v"
    done
    /usr/bin/time -o "$w/meter.tsv" -a -f "heap\t%e\t%x" timeout 180 taskset -c 8 \
        python3 -B - "$p" "$h" "$version" "$YUMARK_FONTS/latinmodern-math.otf" > "$w/heap.jsonl" <<'PY'
from pathlib import Path
import sys

p, workers, version, font = sys.argv[1:]
sys.path.insert(0, str(Path(p).parent / "2026-12-28-vm-slots"))
from bench import compare

for task in ("paths", "graphics"):
    compare(Path(workers), task, f"examples/yumark_{task}/main.yu", "heap", [font], False, version)
    for v in ("before", version):
        data = (Path(workers) / f"{task}-heap-{v}.commands").read_bytes()
        assert data == (Path(workers) / f"{task}-run-{v}.out").read_bytes()
PY
fi
# Pass the exact worker directory to optional repeated execution checks.
printf '%s\n' "$h" > "$w/workers.last"
