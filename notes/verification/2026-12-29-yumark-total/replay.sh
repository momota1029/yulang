# Run from the repository root with the documented Linux tools and fonts.
set -euo pipefail
ulimit -s 65536
v=$(realpath notes/verification)
d="$v/2026-12-28-name-lookup"
p="$v/2026-12-28-body-storage"
m="$v/2026-12-28-vm-operands"
h="$v/2026-12-28-effect-paths"
a="$v/2026-12-29-yumark-total"
export YUAMI_CACHE=off YULANG_CACHE=off
unset MIMALLOC_ALLOW_THP MIMALLOC_PURGE_DELAY
log=$(mktemp)
trap 'rm -f "$log"' EXIT
bash "$d/measure.sh" c68cbe0c8b cumulative \
    c68cbe0c8b^..c68cbe0c8b a75d662693^..2b8db7cc18 2e08b5d0ca^..f8995f778b \
    2a05f77567^..dde2ee43c1 ed6f692e37^..311f6d8568 f705bc788f..9028612904 \
    53cffb001e..e389f5973c | tee "$log"
w=$(awk '/^Workspace /{print $2;exit}' "$log")
test -s "$w/profile.jsonl"
(
    cd "$w/before"
    dir="$w/target/release/build"
    deps=()
    for path in "$dir"/*/*/out; do deps+=(-L "dependency=$path"); done
    for name in mimalloc libc serde serde_json; do
        lib=$(find "$dir" -name "lib$name-*.rlib" -print -quit)
        test -f "$lib"
        deps+=(--extern "$name=$lib")
    done
    for side in before after; do
        rustc --edition 2024 -C opt-level=3 "$h/handlers.rs" "${deps[@]}" \
            --extern "yu_core=$w/lib$side.rlib" -o "$w/$side-handlers"
        timeout 180 taskset -c 14 "$w/$side-handlers" >"$w/$side-handlers.txt"
    done
    cmp "$w/before-handlers.txt" "$w/after-handlers.txt"
)
bash "$p/bench.sh" "$w" "$w/target" after "$w/before" "$w/fonts" heap metrics
/usr/bin/time -o "$w/meter.tsv" -a -f 'fresh\t%e\t%x' \
    timeout 320 taskset -c 8 python3 -B "$m/fresh.py" "$w" >"$w/fresh.csv"
/usr/bin/time -o "$w/meter.tsv" -a -f 'pages\t%e\t%x' \
    timeout 620 taskset -c 8 python3 -B "$a/pages.py" "$w" >"$w/pages.csv"
python3 -B "$a/joint.py" "$w"
