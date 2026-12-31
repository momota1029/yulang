#!/usr/bin/env bash
# Run at the repository root. Give a fresh output folder and a dedicated Cargo target.
set -euo pipefail
ulimit -s 65536
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off
here=$(realpath "$(dirname "$0")")
notes=$here/..
mkdir "$1"
d=$(realpath "$1")
export CARGO_TARGET_DIR=${2:-$d/target}
mkdir "$d/cases" "$d/compare"
python3 -B "$notes/2026-12-31-ordered-stores/cases_multi.py" prepare "$d"
python3 -B "$notes/2026-12-31-ordered-stores/effects.py" "$d" prepare
python3 -B "$notes/2026-12-31-resumed-loops/branches.py" "$d" prepare
python3 -B "$here/dense.py" prepare "$d/dense"
cp "$d/cases/"every*.{yu,out} "$d/dense/cases/"
cp "$d/dense/cases/"*.{yu,out} "$d/cases/"{split,twice}*.{yu,out} "$d/compare/"
python3 -B - "$here" "$d/compare" <<'PY'
from pathlib import Path
import sys
sys.path.insert(0, sys.argv[1])
from versions import programs
folder = Path(sys.argv[2])
for name, src, answer in programs():
    (folder / (name + '.yu')).write_text(src)
    (folder / (name + '.out')).write_text(str(answer) + '\n')
PY
cargo rustc --release --locked -j4 -p yu-playground --target wasm32-unknown-unknown --lib \
    -- -C link-arg=-z -C link-arg=stack-size=16777216
# Reuse the compiler and bindings setup with this suite's two entry points.
cp "$notes/2026-12-30-ssa-adoption/wasm.sh" "$here/wasm.rs" "$here/play.cjs" "$d/"
bash "$d/wasm.sh" "$CARGO_TARGET_DIR" "$d"
