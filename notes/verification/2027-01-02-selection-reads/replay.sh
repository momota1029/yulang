#!/usr/bin/env bash
# Linux, from the repository root. Pass a new directory as destination.
set -euo pipefail
here=$(realpath "$(dirname "$0")")
mkdir -- "${1:?new output directory}"
out=$(realpath "$1")
d=$(mktemp -d "$out/build.XXXXXXXX")
trap 'rm -r -- "$d"' EXIT
trap 'exit 1' HUP INT TERM
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1 CPU=${CPU:-8}
export CARGO_TARGET_DIR="$d/build" CARGO_BUILD_JOBS=${CARGO_BUILD_JOBS:-7}
export CARGO_INCREMENTAL=0 GIT_CEILING_DIRECTORIES="$d"
unset LONG_CASES RESTART YUAMI_BUILD_PROFILE YUAMI_STANDARD_HEADERS YUMARK_BODY_FONTS YUMARK_FONTS
unset YUAMI_CACHE YULANG_CACHE CARGO_PROFILE_RELEASE_DEBUG CFLAGS RUSTFLAGS
ulimit -c 0
ulimit -s 65536
base=04c029feed35cf01967df55817491acf1e05e423
tip=$(git log -1 --format=%H --diff-filter=A -- "$here/plan.md")
test -n "$tip"
file=lib/std/yumark/typeset.yu
for tree in old new probe; do
    mkdir "$d/$tree"
    git archive "$base" | tar xf - -C "$d/$tree"
done
git diff "$tip~2" "$tip" -- "$file" | git -C "$d/new" apply
last=notes/verification/2027-01-01-vm-literals
old=notes/verification/2027-01-02-selection-demand
prev=notes/verification/2027-01-02-print-initializers
dispatch=notes/verification/2027-01-02-vm-scalar-dispatch
printf '\n' >> "$d/probe/crates/yu-core/src/recursive/branch/vm.rs"
python3 -B "$here/probe.py" "$d/probe"
python3 -B "$old/origins.py" "$d/probe"
cd "$d/old"
python3 -B notes/verification/2027-01-02-print-dispatch/worker.py "$d/old"
node web/playground/scripts/yumark-fonts.mjs "$d/fonts" > "$out/fonts.log" 2>&1
if [[ -f "$d/fonts/STIXTwoMath-Regular.otf" ]]; then mv "$d/fonts/STIXTwoMath-Regular.otf" "$d"; fi
test "$(find "$d/fonts" -name '*.otf' | wc -l)" -eq 8
mkdir "$d/input"
python3 -B - "$d/input" <<'PY'
from pathlib import Path
from runpy import run_path
import sys
run_path("notes/verification/2026-12-30-typesetting-costs/pages.py")["sources"](Path(sys.argv[1]))
PY
for version in before after; do
    src=old
    marker='my add_script_or_atom(f: metrics'
    if [[ "$version" == after ]]; then
        src=new
        marker='my add_atom(f: metrics'
    fi
    (
        cd "$d/$src"
        # Archives can predate the previous build when sharing a target directory.
        touch "$file" crates/yu-core/src/lib.rs
        YUAMI_STANDARD_HEADERS="$d/$version.headers" bash scripts/release/build-checked.sh --bin yulang
        cp "$CARGO_TARGET_DIR/release/yuami" "$d/$version"
        bash "$d/old/$last/link.sh" "$CARGO_TARGET_DIR/release" "$d/worker-$version"
    ) > "$out/$version.log" 2>&1
    (
        cd "$d/probe"
        export CARGO_PROFILE_DEV_DEBUG=0 CARGO_TARGET_DIR="$d/dev"
        cp "$d/$src/$file" "$file"
        cargo build --locked -j3 -p yu-core --features syntax,pdf --bin yuami
    ) > "$out/trace-$version.log" 2>&1
    for exe in "$d/$version" "$d/worker-$version" "$d/dev/debug/yuami"; do
        grep -aFq "$marker" "$exe"
    done
    bash "$here/run.sh" "$d" "$version"
    python3 -B "$here/stats.py" "$d/access-$version" "$out/$version-links.csv" > "$out/$version.csv"
    timeout 90 python3 -B "$prev/profile.py" "$d" "$version" > "$out/profile-$version.log"
    sed "s/--branch-sim=no/--branch-sim=yes/" "$prev/instructions.sh" | bash -s -- "$d" "$version"
    bash "$dispatch/calls.sh" "$d" "$version"
done
for f in "$d"/access-before/*.{pdf,out}; do cmp "$f" "$d/access-after/${f##*/}"; done
ln -s before.headers "$d/standard.headers"
python3 -B notes/verification/2027-01-02-bundled-print/records.py "$d" > "$out/records.csv"
python3 -B "$prev/decode.py" "$d" before after > "$out/cpu.csv"
python3 -B "$dispatch/counts.py" "$d" before after > "$out/counts.csv"
python3 -B "$dispatch/edges.py" "$d" before after > "$out/edges.csv"
bash "$here/times.sh" "$d" "$out"
bash "$here/outputs.sh" "$d" "$out"
bash notes/verification/2027-01-01-print-restore/check-bundled.sh "$CARGO_TARGET_DIR" "$d"
"$d/article-tests" --test-threads=1
python3 -B "$here/report.py" "$out" "$d"
