# Use the two release libraries saved by the compare mode of measure.sh.
set -euo pipefail
ulimit -s 65536
d=$(realpath notes/verification/2026-12-28-effect-paths)
p=$d/../2026-12-28-body-storage
w=$(realpath "${1:?workspace printed by measure.sh}")
dir="$w/target/release/build"
workers=$(mktemp -d "$w/calls.XXXXXXXX")
export YUAMI_CACHE=off YULANG_CACHE=off YUMARK_FONTS="$w/fonts"
unset MIMALLOC_ALLOW_THP MIMALLOC_PURGE_DELAY
deps=()
for path in "$dir"/*/*/out; do deps+=(-L "dependency=$path"); done
for name in mimalloc libc serde serde_json; do
    lib=$(find "$dir" -name "lib$name-*.rlib" -print -quit)
    test -f "$lib"
    deps+=(--extern "$name=$lib")
done
cd "$w/before"
for v in before after; do
    for file in "$p/compile.rs" "$d/handlers.rs"; do
        rustc --edition 2024 -C opt-level=3 "$file" "${deps[@]}" --extern "yu_core=$w/lib$v.rlib" \
            -o "$workers/$v-$(basename "$file" .rs)"
    done
    timeout 180 "$workers/$v-handlers" > "$w/$v-handlers.txt"
done
cmp "$w/before-handlers.txt" "$w/after-handlers.txt"
for start in 0 1; do
    /usr/bin/time -o "$w/meter.tsv" -a -f "paired-$start\t%e\t%x" \
        timeout 300 taskset -c 8 python3 -B - "$p" "$workers" "$start" > "$w/times-$start.jsonl" <<'PY'
from pathlib import Path
import sys

sys.path.insert(0, sys.argv[1])
from bench import compare

for i, task in enumerate(("paths", "graphics")):
    compare(Path(sys.argv[2]), task, "after", "compile", "", (int(sys.argv[3]) + i) % 2)
PY
done
