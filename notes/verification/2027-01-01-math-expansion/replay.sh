#!/usr/bin/env bash
# Run at the repository root with an unused directory for the small result files.
set -euo pipefail
ulimit -s 65536
ulimit -c 0
unset YUAMI_STANDARD_HEADERS YUAMI_CACHE YULANG_CACHE YUMARK_FONTS YUMARK_BODY_FONTS
export CARGO_BUILD_JOBS=6 CARGO_NET_OFFLINE=true PYTHONDONTWRITEBYTECODE=1
here=$(realpath "$(dirname "$0")")
v=$(dirname "$here")
startup="$v/2027-01-01-print-startup"
mkdir "$1"
out=$(realpath "$1")
work=$(mktemp -d "$out/work.XXXXXXXX")
trap 'rm -r -- "$work"' EXIT
trap 'exit 1' INT HUP TERM
export CARGO_TARGET_DIR="$work/target"
baseline=5770ed73a711b2e8c8dbecadfcc4ab20b68aa837
library=lib/std/yumark/typeset.yu
mkdir "$work/src"
git archive "$baseline" | tar xf - -C "$work/src"
node web/playground/scripts/yumark-fonts.mjs "$work/fonts"
python3 - "$v/2026-12-30-typesetting-costs/pages.py" "$work/input" <<'PY'
from runpy import run_path
from pathlib import Path
import sys
run_path(sys.argv[1])["sources"](Path(sys.argv[2]))
PY
for name in base compact; do
    if [[ $name == compact ]]; then
        git show 1070e1703a84bc3f4feaad89055bfec1884bbff3:"$library" > "$work/src/$library"
    fi
    (cd "$work/src" && cargo build --locked --offline --release -p yu-core --features syntax,pdf --bin yuami)
    cp "$CARGO_TARGET_DIR/release/yuami" "$work/$name"
    bash "$startup/words.sh" "$CARGO_TARGET_DIR" "$work/input/paper" "$work/$name-count" > "$out/$name-words.txt"
done
bash "$here/check.sh" "$work" > "$out/pdf.tsv"
for case in paper math auto; do
    timeout 120 taskset -c 2 python3 "$here/measure.py" "$work" "$case" > "$out/$case.csv"
    python3 "$startup/report.py" "$out/$case.csv"
done
