# Isolate the first edit in a running session. The worker for the paired
# timing runs has none of the Callgrind hooks below. Linux only.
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
cat > "$h/hooks.c" <<'C'
#include <valgrind/callgrind.h>
void begin_edit(void) { CALLGRIND_START_INSTRUMENTATION; CALLGRIND_ZERO_STATS; }
void end_edit(void) { CALLGRIND_STOP_INSTRUMENTATION; }
C
cc -O2 -c "$h/hooks.c" -o "$h/hooks.o"
# The no-argument C functions only issue Valgrind client requests.
sed -e '/^fn main()/i unsafe extern "C" { fn begin_edit(); fn end_edit(); }' \
    -e '/let pages = sample/i\            if line == "edit" { unsafe { begin_edit() } }' \
    -e '/let pages = sample/a\            if line == "edit" { unsafe { end_edit() } }' \
    "$v/preview.rs" >"$h/profile.rs"
for side in before after; do
    rustc --edition 2024 -C opt-level=3 "$h/profile.rs" "${deps[@]}" \
        --extern "yu_core=$w/lib$side.rlib" -C link-arg="$h/hooks.o" -o "$h/$side"
done
cd "$source_root"
for t in paths graphics; do
    for side in before after; do
        output="$w/$t-$side-edit"
        printf 'open\nfirst\nreveal\nedit\n' | /usr/bin/time -o "$w/meter.tsv" -a \
            -f "$t-$side-edit\t%e\t%x" timeout 175 taskset -c 12 \
            valgrind --tool=callgrind --instr-atstart=no --callgrind-out-file="$output.cg" \
            "$h/$side" "examples/yumark_$t" "$output.json" "$YUMARK_FONTS" \
            >"$output.out" 2>"$output.log"
        cmp "$w/$t-before-edit.json" "$output.json"
        grep '^totals: ' "$output.cg"
    done
done
