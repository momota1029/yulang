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
baseline=2c2fa85481538b6f99fec4e443a15846d585b802
tape=556507c6e5716a48af3a76ce0fb7f3cded2454c8
compact=79c22e815d5bb389b19293a58118831196fdae87
library=lib/std/yumark/typeset.yu
mkdir "$work/src"
git archive "$baseline" | tar xf - -C "$work/src"
# Apply just the measured changes, excluding later work on the same library.
git diff "$tape^" "$tape" -- crates/yu-core/src | git -C "$work/src" apply --no-index
node web/playground/scripts/yumark-fonts.mjs "$work/fonts"
python3 - "$v/2026-12-30-typesetting-costs/pages.py" "$work/input" <<'PY'
from runpy import run_path
from pathlib import Path
import sys
run_path(sys.argv[1])["sources"](Path(sys.argv[2]))
PY
for name in base compact; do
    if [[ $name == compact ]]; then
        git diff "$compact^" "$compact" -- "$library" | git -C "$work/src" apply --no-index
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
