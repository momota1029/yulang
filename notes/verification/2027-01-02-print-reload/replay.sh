#!/usr/bin/env bash
# Run from the root of a clone containing both revisions, on x86-64 Linux.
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
base=be7dcd930c160e7705e64424cd116173a7e0ebd1
tip=$(git log -1 --format=%H --diff-filter=A -- "$here/plan.md")
test -n "$tip"
branch=crates/yu-core/src/recursive/branch
vm=$branch/vm
for tree in old new; do
    mkdir "$d/$tree"
    git archive "$base" | tar xf - -C "$d/$tree"
done
git diff "$tip~2" "$tip" -- lib/std/yumark/typeset.yu "$branch/image.rs" "$branch/image/tape.rs" "$vm.rs" "$vm/handlers.rs" crates/yu-core/tests/yumark_session.rs | git -C "$d/new" apply
prev=notes/verification/2027-01-02-print-initializers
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
for version in before after; do
    src=old
    header=standard
    if [[ $version == after ]]; then src=new; header=after; fi
    (
        cd "$d/$src"
        touch lib/std/yumark/typeset.yu crates/yu-core/src/lib.rs
        YUAMI_STANDARD_HEADERS="$d/$header.headers" bash scripts/release/build-checked.sh --bin yulang
        cp "$CARGO_TARGET_DIR/release/yuami" "$d/$version"
    ) > "$out/$version.log" 2>&1
    cp -a "$d/$src" "$d/probe-$version"
    python3 -B "$here/probe.py" "$d/probe-$version"
    (
        cd "$d/probe-$version"
        export CARGO_PROFILE_DEV_DEBUG=0 CARGO_TARGET_DIR="$d/dev"
        touch crates/yu-core/src/lib.rs
        cargo build --locked -j3 -p yu-core --features syntax,pdf --example standard_headers
        cp "$CARGO_TARGET_DIR/debug/examples/standard_headers" "$d/test-$version"
    ) > "$out/check-$version.log" 2>&1
    bash "$here/read.sh" "$d" "$version" > "$d/$version.csv"
    timeout 120 python3 -B "$prev/profile.py" "$d" "$version" > "$out/profile-$version.log"
    sed 's/timeout 48/timeout 105/' "$prev/instructions.sh" | bash -s -- "$d" "$version"
done
ln -s probe-after "$d/probe-cross"
ln -s test-after "$d/test-cross"
ln -s standard.headers "$d/cross.headers"
bash "$here/read.sh" "$d" cross > "$d/cross.csv"
bash "$here/tables.sh" "$d" "$out"
bash "$here/times.sh" "$d" "$out"
bash notes/verification/2027-01-02-selection-reads/outputs.sh "$d" "$out"
python3 -B "$here/accents.py" "$d" before after > "$out/accents.tsv"
bash "$here/live.sh" "$d"
cd "$d/new"
bash notes/verification/2027-01-01-print-restore/check-bundled.sh "$CARGO_TARGET_DIR" "$d"
"$d/article-tests" --test-threads=1
