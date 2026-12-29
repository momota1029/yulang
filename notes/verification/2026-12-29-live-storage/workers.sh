# Build allocation, execution, compiler timing and instruction-count probes.
set -euo pipefail
d=$(dirname "$(realpath "$0")")
p="$d/../2026-12-28-body-storage"
source_root=$(realpath "$1")
out=$(realpath "$2")
label=$3
lib=$(realpath "$4")
h="$out/$label-src"
mkdir -p "$h"
cd "$source_root"
cp "$p/../2026-12-28-vm-slots/run.rs" "$h/run.rs"
ln -sf "$source_root/crates/yu-core/examples/math_pdf/measure.rs" "$h/measure.rs"
ln -sfn "$source_root/crates/yu-core/examples/math_pdf/measure" "$h/measure"
python3 -B "$p/../2026-12-28-print-fields/worker.py" "$h"
deps=()
for path in "$lib"/build/*/*/out "$lib"/deps; do
    if [[ -d $path ]]; then deps+=(-L "dependency=$path"); fi
done
for name in mimalloc krilla rustybuzz libc serde serde_json; do
    found=$(find -L "$lib/build" -name "lib$name-*.rlib" -print -quit)
    if [[ ! -f $found ]]; then found=$(find -L "$lib/deps" -name "lib$name-*.rlib" -print -quit); fi
    test -f "$found"
    deps+=(--extern "$name=$found")
done
deps+=(--extern "yu_core=$lib/libyu_core.rlib")
rustc --edition 2024 -O "$p/../2026-12-27-inference-storage/count.rs" "${deps[@]}" -o "$out/$label-count"
if [[ "$label" != hold ]]; then
    rustc --edition 2024 -O "$p/compile.rs" "${deps[@]}" -o "$out/$label-compile"
    rustc --edition 2024 -O "$h/metrics.rs" "${deps[@]}" -o "$out/$label-run"
    cc -o "$h/toggle.o" -O2 -c -x c - <<'C'
#include <valgrind/callgrind.h>
void toggle(void) { CALLGRIND_TOGGLE_COLLECT; }
C
    sed -e '/^fn main()/i unsafe extern "C" { fn toggle(); }' \
        -e '/let script = lib/i\        unsafe { toggle(); }' \
        -e '/let compile = start/i\        unsafe { toggle(); }' "$p/compile.rs" > "$h/ir.rs"
    rustc --edition 2024 -O "$h/ir.rs" "${deps[@]}" -C link-arg="$h/toggle.o" -o "$out/$label-ir"
fi
