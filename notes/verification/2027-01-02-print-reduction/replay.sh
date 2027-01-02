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
file=lib/std/yumark/typeset.yu
case "${2:-first}" in
    first)
        base=0a496c64acbeb97dd8494bc13abea3a288f6658b
        old_marker='my add_atom(f: metrics'
        new_marker='my finish_child(f: metrics'
        cp "$here/first.diff" "$d/change.diff"
        ;;
    direct)
        base=d038db50e92d9b93aadf7a13dd6d5a8314a44a86
        old_marker='my finish(f: metrics, p: frame) = {'
        new_marker='my finish(f: metrics, p: frame, pad)'
        tip=$(git log -1 --format=%H --diff-filter=A -- "$here/direct/plan.md")
        test -n "$tip"
        git diff "$tip~2" "$tip" -- "$file" > "$d/change.diff"
        ;;
    *) exit 2 ;;
esac
for tree in old new probe; do
    mkdir "$d/$tree"
    git archive "$base" | tar xf - -C "$d/$tree"
done
git -C "$d/new" apply "$d/change.diff"
v=notes/verification
last="$v/2027-01-01-vm-literals"
reads="$v/2027-01-02-selection-reads"
prev="$v/2027-01-02-print-initializers"
dispatch="$v/2027-01-02-vm-scalar-dispatch"
reload="$v/2027-01-02-print-reload"
prior="$v/2027-01-02-print-transfers"
python3 -B "$prior/probe.py" "$d/probe"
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
    marker=$old_marker
    export CARGO_TARGET_DIR="$d/build" CARGO_BUILD_JOBS=7
    if [[ "$version" == after ]]; then
        src=new
        marker=$new_marker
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
    sed 's/timeout 70/timeout 110/' "$reads/run.sh" | bash -s -- "$d" "$version"
    python3 -B "$reads/stats.py" "$d/access-$version" "$d/links-$version.csv" > "$d/groups-$version.csv"
    python3 -B "$prior/stats.py" "$d" "$version" "$out"
    cp "$d/links-$version.csv" "$out/$version-links.csv"
    sed 's/dwarf,8192/dwarf,256/' "$prev/profile.py" | timeout 90 python3 -B - "$d" "$version" > "$out/profile-$version.log"
    sed "s/timeout 48/timeout 105/;s/--branch-sim=no/--branch-sim=yes/" "$prev/instructions.sh" | bash -s -- "$d" "$version"
    bash "$dispatch/calls.sh" "$d" "$version"
done
for f in "$d"/access-before/*.{pdf,out}; do cmp "$f" "$d/access-after/${f##*/}"; done
ln -s before.headers "$d/standard.headers"
python3 -B "$here/sizes.py" "$d" "$out" > "$out/sizes.csv"
python3 -B "$v/2027-01-02-bundled-print/records.py" "$d" > "$out/records.csv"
python3 -B "$prev/decode.py" "$d" before after > "$out/cpu.csv"
python3 -B "$dispatch/counts.py" "$d" before after > "$out/counts.csv"
python3 -B "$dispatch/edges.py" "$d" before after > "$out/edges.csv"
bash "$here/locality.sh" "$d" before after
python3 -B "$here/locality.py" "$d" before after > "$out/locality.csv"
bash "$prior/times.sh" "$d" "$out" pilot
bash "$here/extend.sh" "$d" "$out"
bash "$here/repeat.sh" "$d" "$out"
python3 -B "$here/repeat.py" "$out"
python3 -B "$here/cases.py" "$d" before after > "$out/reduction.tsv"
python3 -B "$prior/cases.py" "$d" before after > "$out/math.tsv"
mkdir "$d/complete"
cp "$d/fonts"/*.otf "$d/complete/"
for name in lmsans10-bold lmsans{8,9,10,12,17}-regular lmroman{9,12,17}-regular lmroman12-bold; do
    cp "$(kpsewhich "$name.otf")" "$d/complete/"
done
python3 -B "$here/anchors.py" "$d" before after > "$out/positions.tsv"
bash "$reads/outputs.sh" "$d" "$out"
python3 -B "$reload/accents.py" "$d" before after > "$out/accents.tsv"
sed 's|dir="$d/build/release"|dir="$d/release-new/release"|' "$reload/live.sh" | bash -s -- "$d"
(cd "$d/new"; bash "$v/2027-01-01-print-restore/check-bundled.sh" "$CARGO_TARGET_DIR" "$d"; "$d/article-tests" --test-threads=1)
python3 -B "$prior/report.py" "$out" "$d"
