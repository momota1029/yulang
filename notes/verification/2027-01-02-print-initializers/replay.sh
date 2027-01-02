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
unset YUAMI_BUILD_PROFILE YUAMI_STANDARD_HEADERS YUMARK_BODY_FONTS YUMARK_FONTS
unset YUAMI_CACHE YULANG_CACHE CARGO_PROFILE_RELEASE_DEBUG CFLAGS RUSTFLAGS
ulimit -c 0
ulimit -s 65536
mkdir "$d/old" "$d/new"
# Isolate this change from unrelated work merged after the timed revision.
base=3d294ed9a732e35581af357d061692e21f5c74e1
change=$(git log -1 --format=%H --diff-filter=A HEAD -- "$here/replay.sh")
test -n "$change"
git archive "$base" | tar xf - -C "$d/old"
git archive "$base" | tar xf - -C "$d/new"
git diff "$change^" "$change" -- crates/yu-core | git -C "$d/new" apply -
for version in before after; do
    if [[ "$version" = before ]]; then
        src=old
        headers=standard
    else
        src=new
        headers=after
    fi
    (
        cd "$d/$src"
        YUAMI_STANDARD_HEADERS="$d/$headers.headers" bash scripts/release/build-checked.sh --bin yulang
        cp "$CARGO_TARGET_DIR/release/yuami" "$d/$version"
        cp "$CARGO_TARGET_DIR/release/examples/standard_headers" "$d/headers-$version"
    ) > "$out/$version.log" 2>&1
done
bash "$here/observe.sh" "$d" > "$out/verified.csv"
bash "$here/shapes.sh" "$d" > "$out/shapes.csv"
(
cd "$d/new"
prior=notes/verification/2027-01-02-bundled-print
probe=notes/verification/2027-01-02-print-inflate
python3 -B "$prior/records.py" "$d" > "$out/records.csv"
node web/playground/scripts/yumark-fonts.mjs "$d/fonts" > "$out/fonts.log" 2>&1
if [[ -f "$d/fonts/STIXTwoMath-Regular.otf" ]]; then mv "$d/fonts/STIXTwoMath-Regular.otf" "$d"; fi
test "$(find "$d/fonts" -name '*.otf' | wc -l)" -eq 8
mkdir "$d/input"
python3 -B - "$d/input" <<'END'
from pathlib import Path
from runpy import run_path
import sys
run_path("notes/verification/2026-12-30-typesetting-costs/pages.py")["sources"](Path(sys.argv[1]))
END
for version in before after; do
    timeout 80 python3 -B "$here/profile.py" "$d" "$version" > "$out/profile-$version.log"
    bash "$here/instructions.sh" "$d" "$version"
done
python3 -B "$here/decode.py" "$d" before after > "$out/cpu.csv"
python3 -B "$here/counts.py" "$d" before after > "$out/counts.csv"
timeout 90 python3 -B "$prior/measure.py" "$d" time repeat > "$out/wall.csv"
timeout 90 python3 -B "$here/intervals.py" "$d" > "$out/intervals.csv"
bash "$here/memory.sh" "$d" > "$out/memory.csv"
python3 -B "$probe/summary.py" "$out"
timeout 150 bash notes/verification/2027-01-01-print-restore/check-bundled.sh "$CARGO_TARGET_DIR" "$d"
timeout 150 "$d/article-tests" --test-threads=1
)
