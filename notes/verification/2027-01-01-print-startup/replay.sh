#!/usr/bin/env bash
# From the repository root, with an unused destination. Measurements use CPU 2.
set -euo pipefail
ulimit -s 65536
ulimit -c 0
export PYTHONDONTWRITEBYTECODE=1 CARGO_BUILD_JOBS=5 CARGO_NET_OFFLINE=true
unset YUAMI_STANDARD_HEADERS YUAMI_CACHE YULANG_CACHE YUMARK_BODY_FONTS YUMARK_FONTS
here=$(realpath "$(dirname "$0")")
v=$(dirname "$here")
mkdir "$1"
out=$(realpath "$1")
work=$(mktemp -d "$out/work.XXXXXXXX")
trap 'rm -r -- "$work"' EXIT
trap 'exit 1' HUP INT TERM
export CARGO_TARGET_DIR="$work/target"
base=6cd4d5d1267a7f674123ab7688bc44bd4ae04b55
change=556507c6e5716a48af3a76ce0fb7f3cded2454c8
node web/playground/scripts/yumark-fonts.mjs "$work/fonts"
python3 - "$v/2026-12-30-typesetting-costs/pages.py" "$work/input" <<'PY'
from pathlib import Path
from runpy import run_path
import sys
run_path(sys.argv[1])["sources"](Path(sys.argv[2]))
PY
for label in before diagnostic after shared; do
    tree="$work/$label-src"
    mkdir "$tree"
    git archive "$base" | tar xf - -C "$tree"
    case "$label" in
        diagnostic)
            python3 "$v/2026-12-30-print-wall/split.py" "$tree"
            python3 "$v/2026-12-30-print-work/instrument.py" "$tree"
            python3 "$here/detail.py" "$tree"
            ;;
        after|shared)
            git diff "$change^" "$change" -- crates/yu-core/src | git -C "$tree" apply --no-index
            if [[ $label == shared ]]; then
                git -C "$tree" apply --no-index --unidiff-zero "$here/trial.diff"
            fi
            ;;
    esac
    (
        cd "$tree"
        if [[ $label != before ]]; then cargo clean --offline --release -p yu-core; fi
        cargo build --locked --offline --release -p yu-core --features syntax,pdf --bin yuami
    )
    cp "$CARGO_TARGET_DIR/release/yuami" "$work/$label"
    if [[ $label == after || $label == shared ]]; then
        bash "$here/words.sh" "$CARGO_TARGET_DIR" "$work/input/paper" "$work/$label-count" > "$out/$label-words.txt"
    fi
done
mkdir "$work/profile-after"
bash "$here/profile.sh" "$work/before" "$work/input/paper" "$work" > "$out/before.log"
bash "$here/profile.sh" "$work/after" "$work/input/paper" "$work/profile-after" > "$out/after.log"
cmp "$work/cold.pdf" "$work/profile-after/cold.pdf"
python3 "$here/inspect_tape.py" "$work/profile-cache" "$work/profile-after/profile-cache" > "$out/streams.txt"
for mode in cold same; do
    cp "$work/$mode.report" "$out/before-$mode.report"
    cp "$work/profile-after/$mode.report" "$out/after-$mode.report"
done
bash "$here/diagnose.sh" "$work/diagnostic" "$work/input/paper" "$work" > "$out/stages.txt"
(cd "$work/before-src" && python3 "$here/trace.py" "$work/trace.err") > "$out/steps.tsv"
(cd "$work/before-src" && bash "$here/check-math.sh" "$work/before" "$work/shared" "$work") > "$out/pdf.tsv"
for name in math paper fonts; do
    timeout 160 taskset -c 2 python3 "$here/compare.py" "$work/case-$name" \
        "$work/before" "$work/after" "$work/shared" "$work/fonts" "$name" > "$out/$name.csv"
    python3 "$here/report.py" "$out/$name.csv"
done
