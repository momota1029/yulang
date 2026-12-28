# Build the same checks against each release library from measure.sh.
set -euo pipefail
ulimit -s 65536
w=$(realpath "${1:?workspace}")
p=$(dirname "$(realpath "$0")")
h=$(realpath notes/verification/2026-12-28-effect-paths)
export YUAMI_CACHE=off YULANG_CACHE=off YUMARK_FONTS="$w/fonts"
dir="$w/target/release/build"
deps=()
for path in "$dir"/*/*/out; do deps+=(-L "dependency=$path"); done
for name in mimalloc libc serde serde_json; do
    lib=$(find "$dir" -name "lib$name-*.rlib" -print -quit)
    test -f "$lib"
    deps+=(--extern "$name=$lib")
done
cd "$w/before"
for src in "$p/links.rs" "$h/handlers.rs"; do
    suffix=$(basename "$src" .rs)
    for v in before after; do
        name="$w/$v-$suffix"
        rustc --edition 2024 -C opt-level=3 "$src" "${deps[@]}" \
            --extern "yu_core=$w/lib$v.rlib" -o "$name"
        timeout 450 "$name" >"$name.txt"
        wc -lc "$name.txt"
    done
    cmp "$w/before-$suffix.txt" "$w/after-$suffix.txt"
done
