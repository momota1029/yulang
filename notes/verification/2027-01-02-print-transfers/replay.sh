#!/usr/bin/env bash
# From repository root on Linux. The destination must not exist.
set -euo pipefail
here=$(realpath "$(dirname "$0")")
mkdir -- "${1:?new output directory}"
out=$(realpath "$1")
d=$(mktemp -d "$out/build.XXXXXXXX")
trap 'rm -r -- "$d"' EXIT
trap 'exit 1' HUP INT TERM
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1 CPU=${CPU:-8}
export CARGO_INCREMENTAL=0 GIT_CEILING_DIRECTORIES="$d"
unset LONG_CASES RESTART YUAMI_BUILD_PROFILE YUAMI_STANDARD_HEADERS YUMARK_BODY_FONTS YUMARK_FONTS
unset YUAMI_CACHE YULANG_CACHE CARGO_PROFILE_RELEASE_DEBUG CFLAGS RUSTFLAGS
ulimit -c 0
ulimit -s 65536
base=3c1d3281fae6a7605ea989bca150a81af231afa4
tip=$(git log -1 --format=%H --diff-filter=A -- "$here/plan.md")
test -n "$tip"
file=lib/std/yumark/typeset.yu
for tree in old new probe; do
    mkdir "$d/$tree"
    git archive "$base" | tar xf - -C "$d/$tree"
done
git diff "$tip~2" "$tip" -- "$file" | git -C "$d/new" apply
v=notes/verification
last="$v/2027-01-01-vm-literals"
reads="$v/2027-01-02-selection-reads"
prev="$v/2027-01-02-print-initializers"
dispatch="$v/2027-01-02-vm-scalar-dispatch"
reload="$v/2027-01-02-print-reload"
python3 -B "$here/probe.py" "$d/probe"
cd "$d/old"
python3 -B "$v/2027-01-02-print-dispatch/worker.py" "$d/old"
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
    marker='if ordinary_bar: child else:'
    export CARGO_TARGET_DIR="$d/build" CARGO_BUILD_JOBS=7
    if [[ "$version" == after ]]; then
        src=new
        marker='my kern_fields(b: math_box)'
        export CARGO_TARGET_DIR="$d/release-new" CARGO_BUILD_JOBS=5
    fi
    (
        cd "$d/$src"
        YUAMI_STANDARD_HEADERS="$d/$version.headers" bash scripts/release/build-checked.sh --bin yulang
        cp "$CARGO_TARGET_DIR/release/yuami" "$d/$version"
        bash "$d/old/$last/link.sh" "$CARGO_TARGET_DIR/release" "$d/worker-$version"
    ) > "$out/$version.log" 2>&1
    (
        cd "$d/probe"
        export CARGO_PROFILE_DEV_DEBUG=0 CARGO_TARGET_DIR="$d/dev"
        cp "$d/$src/$file" "$file"
        cargo build --locked -j4 -p yu-core --features syntax,pdf --bin yuami
    ) > "$out/trace-$version.log" 2>&1
    for exe in "$d/$version" "$d/worker-$version" "$d/dev/debug/yuami"; do
        grep -aFq "$marker" "$exe"
    done
    bash "$reads/run.sh" "$d" "$version"
    python3 -B "$reads/stats.py" "$d/access-$version" "$d/links-$version.csv" > "$d/groups-$version.csv"
    python3 -B "$here/stats.py" "$d" "$version" "$out"
    cp "$d/links-$version.csv" "$out/$version-links.csv"
    sed 's/dwarf,8192/dwarf,256/' "$prev/profile.py" | timeout 90 python3 -B - "$d" "$version" > "$out/profile-$version.log"
    sed "s/timeout 48/timeout 105/;s/--branch-sim=no/--branch-sim=yes/" "$prev/instructions.sh" | bash -s -- "$d" "$version"
    bash "$dispatch/calls.sh" "$d" "$version"
done
for f in "$d"/access-before/*.{pdf,out}; do cmp "$f" "$d/access-after/${f##*/}"; done
ln -s before.headers "$d/standard.headers"
python3 -B "$v/2027-01-02-bundled-print/records.py" "$d" > "$out/records.csv"
python3 -B "$prev/decode.py" "$d" before after > "$out/cpu.csv"
python3 -B "$dispatch/counts.py" "$d" before after > "$out/counts.csv"
python3 -B "$dispatch/edges.py" "$d" before after > "$out/edges.csv"
bash "$here/times.sh" "$d" "$out" pilot
bash "$here/times.sh" "$d" "$out" extend
bash "$here/recheck.sh" "$d" "$out"
python3 -B "$here/memory.py" "$d" > "$out/memory.csv"
python3 -B "$here/mappings.py" "$d" > "$out/mappings.csv"
python3 -B "$here/resident.py" "$d" > "$out/resident.csv"
python3 -B "$here/cases.py" "$d" before after > "$out/math.tsv"
bash "$reads/outputs.sh" "$d" "$out"
python3 -B "$reload/accents.py" "$d" before after > "$out/accents.tsv"
sed 's|dir="$d/build/release"|dir="$d/release-new/release"|' "$reload/live.sh" | bash -s -- "$d"
(cd "$d/new"; bash "$v/2027-01-01-print-restore/check-bundled.sh" "$CARGO_TARGET_DIR" "$d"; "$d/article-tests" --test-threads=1)
python3 -B "$here/report.py" "$out" "$d"
