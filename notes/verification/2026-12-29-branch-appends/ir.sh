# Compile two statistics programs from source. Count the interval from
# entering the compiler to obtaining its register program, excluding I/O.
set -euo pipefail
lib=$(realpath "${1:?release directory}")
out=$(realpath "${2:?output directory}")
ulimit -s 65536
export YULANG_CACHE=off YUAMI_CACHE=off
deps=()
for d in "$lib"/build/*/*/out "$lib/deps"; do
    if [[ -d $d ]]; then
        deps+=(-L "dependency=$d")
        for file in "$d"/libmimalloc-*.rlib; do
            if [[ -f $file ]]; then alloc=$file; fi
        done
    fi
done
cc -O2 -c -x c -o "$out/collect.o" - <<'C'
#include <valgrind/callgrind.h>
void toggle(void) { CALLGRIND_TOGGLE_COLLECT; }
C
PYTHONPATH="$PWD/tools/script-time" python3 -B - "$out" <<'PY'
from pathlib import Path
import summaries
import sys
for case in ("permuted_pairs", "wvar"):
    summaries.prepare(Path(sys.argv[1]), case, True)
PY
cat > "$out/compile.rs" <<'RS'
use std::{env, fs, path::PathBuf, sync::Arc};
use yu_core::effect::nominal::syntax::{Prelude, script::{RunInput, RunTarget}};

#[global_allocator]
static ALLOCATOR: mimalloc::MiMalloc = mimalloc::MiMalloc;

unsafe extern "C" { fn toggle(); }

fn main() {
    let file = PathBuf::from(env::args_os().nth(1).unwrap());
    let source: Arc<str> = fs::read_to_string(&file).unwrap().into();
    let _prelude = Prelude::standard().unwrap();
    unsafe { toggle(); }
    RunInput::standard(&source, Some(&file), true, true)
        .unwrap()
        .execute(|target| {
            let RunTarget::Registers(p) = target else { panic!("expected registers") };
            unsafe { toggle(); }
            println!("{}", p.instructions());
            assert_eq!(p.run(65536).unwrap(), fs::read(file.with_extension("out")).unwrap());
            Ok(Vec::new())
        })
        .unwrap();
}
RS
rustc --edition 2024 -O "$out/compile.rs" "${deps[@]}" \
    -C link-arg="$out/collect.o" --extern "yu_core=$lib/libyu_core.rlib" \
    --extern "mimalloc=$alloc" -o "$out/compile"
for op in permuted_pairs wvar; do
    /usr/bin/time -a -o "$out/meter.tsv" -f "$op\t%e\t%x" \
        timeout 300 valgrind --tool=callgrind --collect-atstart=no \
            --callgrind-out-file="$out/$op.cg" "$out/compile" "$out/$op.yu" \
            >"$out/$op.code" 2>"$out/$op.log" || { tail -8 "$out/$op.log"|cut -c1-132;exit 1; }
    tail -1 "$out/$op.log"
done
