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
# Isolate this change from unrelated work merged after the timed revision.
base=ad8f5a6438ac149b2096c1ff85dcaf737401d5f9
vm=crates/yu-core/src/recursive/branch/vm
new=$(git log -1 --format=%H --diff-filter=A -- "$vm/tape.rs")
test -n "$new"
git archive "$base" | tar xf - -C "$d/old"
git archive "$base" | tar xf - -C "$d/new"
# Apply the two implementation commits, excluding two post-measurement
# changes to production code. Test-only changes do not affect this CLI.
git diff "$new~2" "$new" -- crates/yu-core ":(exclude)$vm/deferred.rs" | git -C "$d/new" apply
sed -i 's|fn get_mut(\&mut self) -> \&mut \[Step\] {|fn get_mut(\&mut self) -> \&mut Vec<Step> {|' "$d/new/$vm/tape.rs"
grep -Fq 'fn get_mut(&mut self) -> &mut Vec<Step>' "$d/new/$vm/tape.rs"
last=notes/verification/2027-01-01-vm-literals
prior=notes/verification/2027-01-02-bundled-print
prev=notes/verification/2027-01-02-print-initializers
dispatch=notes/verification/2027-01-02-print-dispatch
python3 -B "$dispatch/worker.py" "$d/old"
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
    ) > "$out/$version.log" 2>&1
done
cd "$d/old"
python3 -B "$prior/records.py" "$d" > "$out/records.csv"
for version in before after; do
    timeout 80 python3 -B "$prev/profile.py" "$d" "$version" > "$out/profile-$version.log"
    sed "s/--branch-sim=no/--branch-sim=yes/" "$prev/instructions.sh" | bash -s -- "$d" "$version"
done
python3 -B "$prev/decode.py" "$d" before after > "$out/cpu.csv"
python3 -B "$dispatch/counts.py" "$d" before after > "$out/counts.csv"
timeout 100 python3 -B "$here/spans.py" "$d" before after > "$out/spans.csv"
if [[ ${BUSY:-} == 1 ]]; then
    mkdir "$out/busy"
    timeout 90 python3 -B "$prior/measure.py" "$d" time repeat > "$out/busy/wall.csv"
    timeout 90 python3 -B "$here/intervals.py" "$d" > "$out/busy/intervals.csv"
    timeout 90 taskset -c "$CPU" python3 -B "$last/bench.py" "$d" 32 before after > "$out/busy/vm.csv"
    mv "$d/boundaries" "$d/boundaries-busy"
    mv "$d/time-repeat" "$d/time-busy"
fi
timeout 90 python3 -B "$here/wall.py" "$d" time repeat > "$out/wall.csv"
timeout 90 python3 -B "$here/intervals.py" "$d" > "$out/intervals.csv"
timeout 110 bash "$here/memory.sh" "$d" > "$out/memory.csv"
python3 -B notes/verification/2027-01-02-print-inflate/summary.py "$out"
timeout 90 taskset -c "$CPU" python3 -B "$last/bench.py" "$d" 32 before after > "$out/vm.csv"
python3 -B "$last/summary.py" "$out/vm.csv"
timeout 150 bash notes/verification/2027-01-01-print-restore/check-bundled.sh "$CARGO_TARGET_DIR" "$d"
timeout 150 "$d/article-tests" --test-threads=1
