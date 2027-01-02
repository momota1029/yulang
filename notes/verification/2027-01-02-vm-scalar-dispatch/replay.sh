#!/usr/bin/env bash
# Linux x86-64, from the repo root. Leave tables and build logs in a new directory.
set -euo pipefail
here=$(realpath "$(dirname "$0")")
mkdir -- "${1:?new output directory}"
out=$(realpath "$1")
d=$(mktemp -d "$out/build.XXXXXXXX")
trap 'rm -r -- "$d"' EXIT
trap 'exit 1' HUP INT TERM
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1 CPU=${CPU:-8}
export CARGO_TARGET_DIR="$d/target" CARGO_BUILD_JOBS=${CARGO_BUILD_JOBS:-7}
export CARGO_INCREMENTAL=0 GIT_CEILING_DIRECTORIES="$d"
unset LONG_CASES PRINT_RSS YUAMI_BUILD_PROFILE YUAMI_STANDARD_HEADERS YUMARK_BODY_FONTS YUMARK_FONTS
unset YUAMI_CACHE YULANG_CACHE CARGO_PROFILE_RELEASE_DEBUG CFLAGS RUSTFLAGS
ulimit -c 0
ulimit -s 65536
mkdir "$d/old" "$d/new"
# Reapply only the VM changes to the common baseline.
base=8b65d1f036003c5e482cf36bf3c95b78dff77fb1
git archive "$base" | tar xf - -C "$d/old"
git archive "$base" | tar xf - -C "$d/new"
tip=$(git log -1 --format=%H --diff-filter=A -- "$here/plan.md")
test -n "$tip"
git diff "$tip~2" "$tip" -- crates/yu-core/src/recursive/branch | git -C "$d/new" apply
git -C "$d/new" apply "$here/comparison.patch"
use_first_variant() {
    file="$d/new/crates/yu-core/src/recursive/branch/vm/select.rs"
    sed -i '/^    \/\/ Keep the common comparison in the dispatch loop/,+1d; /^impl Binary {$/,+3s/#\[inline(always)\]/#[inline]/' "$file"
    grep -A1 '^impl Binary {' "$file" | grep -Fq '#[inline]'
}
if [[ ${FIRST:-} == 1 ]]; then use_first_variant; fi
last=notes/verification/2027-01-01-vm-literals
prior=notes/verification/2027-01-02-bundled-print
prev=notes/verification/2027-01-02-print-initializers
dispatch=notes/verification/2027-01-02-print-dispatch
python3 -B "$dispatch/worker.py" "$d/old"
python3 -B "$here/fresh.py" "$d/old"
rustfmt --edition 2024 --config skip_children=true "$d/old/$last/twice.rs"
(
    cd "$d/old"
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
)
bash "$here/probe.sh" "$d" > "$out/probe.log" 2>&1
python3 -B "$here/pairs.py" "$d" "$out/sites.csv" > "$out/pairs.csv"
for version in before after; do
    src=old
    headers=standard
    if [[ "$version" = after ]]; then
        src=new
        headers=after
    fi
    (
        cd "$d/$src"
        YUAMI_STANDARD_HEADERS="$d/$headers.headers" bash scripts/release/build-checked.sh --bin yulang
        cp "$CARGO_TARGET_DIR/release/yuami" "$d/$version"
        bash "$d/old/$last/link.sh" "$CARGO_TARGET_DIR/release" "$d/worker-$version"
        bash "$d/old/$last/twice.sh" "$CARGO_TARGET_DIR/release" "$d/twice-$version"
    ) > "$out/$version.log" 2>&1
done
cd "$d/old"
python3 -B "$prior/records.py" "$d" > "$out/records.csv"
for version in before after; do
    timeout 80 python3 -B "$prev/profile.py" "$d" "$version" > "$out/profile-$version.log"
    sed "s/--branch-sim=no/--branch-sim=yes/" "$prev/instructions.sh" | bash -s -- "$d" "$version"
    bash "$here/calls.sh" "$d" "$version"
done
python3 -B "$prev/decode.py" "$d" before after > "$out/cpu.csv"
python3 -B "$here/counts.py" "$d" before after > "$out/counts.csv"
python3 -B "$here/edges.py" "$d" before after > "$out/edges.csv"
timeout 90 python3 -B "$here/twice.py" "$d" 16 before after > "$out/twice.csv"
timeout 90 python3 -B notes/verification/2027-01-02-print-blocks/wall.py "$d" time repeat > "$out/wall.csv"
timeout 90 python3 -B "$here/intervals.py" "$d" > "$out/intervals.csv"
python3 -B notes/verification/2027-01-02-print-inflate/summary.py "$out"
timeout 90 taskset -c "$CPU" python3 -B "$last/bench.py" "$d" 32 before after > "$out/vm.csv"
python3 -B "$last/summary.py" "$out/vm.csv" "$out/twice.csv"
python3 -B "$here/report.py" "$out"
timeout 150 bash notes/verification/2027-01-01-print-restore/check-bundled.sh "$CARGO_TARGET_DIR" "$d"
timeout 150 "$d/article-tests" --test-threads=1

if [[ ${FIRST:-} != 1 && ${COMPARE:-} == 1 ]]; then
    cd "$d/new"
    use_first_variant
    YUAMI_STANDARD_HEADERS="$d/first.headers" bash scripts/release/build-checked.sh --bin yulang > "$out/first.log" 2>&1
    bash "$d/old/$last/link.sh" "$CARGO_TARGET_DIR/release" "$d/worker-first"
    bash "$d/old/$last/twice.sh" "$CARGO_TARGET_DIR/release" "$d/twice-first"
    cd "$d/old"
    timeout 110 taskset -c "$CPU" python3 -B "$here/compare.py" "$d" vm 60 before first after > "$out/three-vm.csv"
    timeout 110 taskset -c "$CPU" python3 -B "$here/compare.py" "$d" twice 24 before first after > "$out/three-twice.csv"
    timeout 157 taskset -c "$CPU" python3 -B "$here/batch.py" "$d" 32 before after > "$out/batch.csv"
    python3 -B "$last/summary.py" "$out/three-vm.csv" "$out/three-twice.csv" "$out/batch.csv"
fi
