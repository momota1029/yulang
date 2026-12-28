# After the compare run, link the same workers to the uninstrumented libraries.
set -euo pipefail
ulimit -s 65536
p=$(realpath notes/verification/2026-12-28-body-storage)
w=$(realpath "${1:?workspace printed by measure.sh}")
target=${2:-$w/target}
version=${3:-after}
source_root=${4:-$w/before}
export YULANG_CACHE=off YUAMI_CACHE=off YUMARK_FONTS="${5:-$w/fonts}"
unset MIMALLOC_ALLOW_THP MIMALLOC_PURGE_DELAY
h=$(mktemp -d "$w/workers.XXXXXXXX")
cp "$p/../2026-12-28-vm-slots/run.rs" "$h/run.rs"
ln -s "$source_root/crates/yu-core/examples/math_pdf/measure.rs" "$h/measure.rs"
ln -s "$source_root/crates/yu-core/examples/math_pdf/measure" "$h/measure"
dir="$target/release/build"
deps=()
for path in "$dir"/*/*/out; do deps+=(-L "dependency=$path"); done
for name in mimalloc krilla rustybuzz libc serde serde_json; do
    lib=$(find "$dir" -name "lib$name-*.rlib" -print -quit)
    test -f "$lib"
    deps+=(--extern "$name=$lib")
done
export ALLOCATOR_RS="$h/allocator.rs"
sed -n -e '/^use std::alloc/p' -e '/^use std::sync::atomic/p' \
    -e '/^#\[global_allocator\]/,/^fn main()/ { /^fn main()/!p; }' \
    "$p/../2026-12-27-inference-storage/count.rs" > "$ALLOCATOR_RS"
echo 'task,version,input_bytes,allocs,reallocs,requested_bytes,peak_growth,retained_growth' > "$w/reload.csv"
for v in before "$version"; do
    for file in "$h/run.rs" "$p/compile.rs" "$p/reload.rs"; do
        rustc --edition 2024 -C opt-level=3 "$file" "${deps[@]}" --extern "yu_core=$w/lib$v.rlib" \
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
