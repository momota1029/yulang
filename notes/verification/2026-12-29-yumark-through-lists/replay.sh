# Run from the repository root with the documented Linux tools and fonts.
set -euo pipefail
ulimit -s 65536
v=$(realpath notes/verification)
d="$v/2026-12-28-name-lookup"
r="$v/2026-12-29-register-defaults"
p="$v/2026-12-28-body-storage"
h="$v/2026-12-28-effect-paths"
a="$v/2026-12-29-yumark-total"
export YUAMI_CACHE=off YULANG_CACHE=off
unset MIMALLOC_ALLOW_THP MIMALLOC_PURGE_DELAY
log=$(mktemp)
trap 'rm -f "$log"' EXIT
ranges=(
    c36ecdd157^..7f33e43e95
    e37deb540c^..1918106a44
    d5282a18d2^..769888dde5
    23c2c0d17a^..914737c499
    5e72202187^..5e72202187
    b7a9d36a05^..7cf8ae8246
    3e3ea6f938^..3e3ea6f938
    18c700528e^..d7428a02ba
    16c8d9e858^..b4c000effe
    c68cbe0c8b^..c68cbe0c8b
    a75d662693^..2b8db7cc18
    2e08b5d0ca^..f8995f778b
    2a05f77567^..dde2ee43c1
    ed6f692e37^..311f6d8568
    f705bc788f..9028612904
    53cffb001e..e389f5973c
)
bash "$d/measure.sh" 7f33e43e95 cumulative "${ranges[@]}" | tee "$log"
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
(
    cd "$w/before"
    export YUMARK_FONTS="$w/fonts"
    /usr/bin/time -o "$w/meter.tsv" -a -f 'repeat\t%e\t%x' timeout 420 taskset -c 8 \
        python3 -B "$r/repeat.py" "$(cat "$w/workers.last")" \
        "$w/fonts/latinmodern-math.otf" after > "$w/repeat.csv"
    python3 -B "$r/steady.py" "$w/repeat.csv"
)
/usr/bin/time -o "$w/meter.tsv" -a -f 'pages\t%e\t%x' \
    timeout 720 taskset -c 8 python3 -B "$a/pages.py" "$w" >"$w/pages.csv"
PYTHONPATH="$a" python3 -B - "$w" <<'CHECK'
from pathlib import Path
import sys
from joint import pooled, pages

root = Path(sys.argv[1])
pooled(root)
pages(root / "pages.csv")
CHECK
