# Work in a temporary directory. Pass a release profile directory and one
# or more standard case names. The two client requests cover the part of
# the checked worker between the "0" and "1" writes.
set -euo pipefail
lib=$(realpath "$1")
out=$(realpath "$2")
shift 2
ulimit -s 65536
ulimit -c 0
export YUAMI_CACHE=off YULANG_CACHE=off
export PYTHONPATH=$PWD/tools/script-time
deps=()
for d in "$lib"/build/*/*/out "$lib/deps"; do
    if [[ -d $d ]]; then
        deps+=(-L "dependency=$d")
        for file in "$d"/libmimalloc-*.rlib; do
            if [[ -f $file ]]; then alloc=$file; fi
        done
    fi
done
cc -o "$out/interval.o" -O2 -c -x c - <<'C'
#include <valgrind/callgrind.h>
void toggle(void) { CALLGRIND_TOGGLE_COLLECT; }
C
python3 -B - "$out" "$@" <<'PY'
import summaries
import sys
from pathlib import Path
root = Path(sys.argv[1])
src = Path("tools/script-time/invocations.rs")
data = src.read_text().replace("../../crates/", str(Path("crates").resolve()) + "/")
data = data.replace("fn main()", 'unsafe extern "C" { fn toggle(); }\nfn main()')
for s in ["self.start = Some(Instant::now());", "self.duration = Some(start.elapsed());"]:
    assert data.count(s) == 1
    data = data.replace(s, "unsafe { toggle(); } " + s)
(root / "interval.rs").write_text(data)
for name in sys.argv[2:]:
    if name in summaries.RESULTS:
        summaries.prepare(root, name, True)
    else:
        # A caller can supply the program and checked output in advance.
        for ext in (".yu", ".out"):
            assert (root / (name + ext)).is_file()
PY
rustc --edition 2024 -O --cfg prepared_columns "$out/interval.rs" "${deps[@]}" \
    -C link-arg="$out/interval.o" --extern "yu_core=$lib/libyu_core.rlib" \
    --extern "mimalloc=$alloc" -o "$out/interval"
for op in "$@";do
    printf '0 1\n' | /usr/bin/time -a -o "$out/meter.tsv" -f "$op-ir\t%e\t%x" \
        timeout 150 valgrind --tool=callgrind --collect-atstart=no \
        --callgrind-out-file="$out/$op.cg" "$out/interval" "$out/$op.yu" "$out/$op.out" \
        >"$out/$op.log" 2>&1 || { tail -14 "$out/$op.log";exit 1; }
    tail -1 "$out/$op.log"
done
