#!/usr/bin/env bash
# Linux, from the repo root. Leave tables and build logs in a new directory.
set -euo pipefail
here=$(realpath "$(dirname "$0")")
mkdir -- "${1:?new output directory}"
out=$(realpath "$1")
d=$(mktemp -d "$out/build.XXXXXXXX")
trap 'rm -r -- "$d"' EXIT
trap 'exit 1' HUP INT TERM
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1 CPU=${CPU:-10}
export CARGO_TARGET_DIR="$d/target" CARGO_BUILD_JOBS=${CARGO_BUILD_JOBS:-6}
export CARGO_INCREMENTAL=0 GIT_CEILING_DIRECTORIES="$d"
unset YUAMI_BUILD_PROFILE YUAMI_STANDARD_HEADERS YUMARK_BODY_FONTS YUMARK_FONTS
unset YUAMI_CACHE YULANG_CACHE CARGO_PROFILE_RELEASE_DEBUG CFLAGS RUSTFLAGS
ulimit -c 0
ulimit -s 65536
mkdir "$d/old" "$d/new"
# Isolate this change from unrelated work merged after the timed revision.
base=c9b87887aa32fdcba8df5b51bef07885ee43b487
change=$(git log -1 --format=%H --diff-filter=A HEAD -- "$here/replay.sh")
test -n "$change"
git archive "$base" | tar xf - -C "$d/old"
git archive "$base" | tar xf - -C "$d/new"
paths=(crates/yu-core Cargo.lock)
if [[ -n "${FIRST:-}" ]]; then
    paths+=(':(exclude)crates/yu-core/src/recursive/branch/image/tape.rs')
fi
git diff "$change^" "$change" -- "${paths[@]}" | git -C "$d/new" apply -
(
    cd "$d/old"
    args=(--locked --release -p yu-core --features syntax,pdf)
    cargo build "${args[@]}" --example standard_headers
    "$CARGO_TARGET_DIR/release/examples/standard_headers" "$d/standard.headers"
    YUAMI_STANDARD_HEADERS="$d/standard.headers" cargo build "${args[@]}" --bin yuami
    cp "$CARGO_TARGET_DIR/release/yuami" "$d/before"
) > "$out/before.log" 2>&1
(
    cd "$d/new"
    YUAMI_STANDARD_HEADERS="$d/after.headers" bash scripts/release/build-checked.sh --bin yulang
    cp "$CARGO_TARGET_DIR/release/yuami" "$d/after"
) > "$out/after.log" 2>&1

cd "$d/new"
prior=notes/verification/2027-01-02-bundled-print
python3 -B "$prior/records.py" "$d" > "$out/records.csv"
node web/playground/scripts/yumark-fonts.mjs "$d/fonts" > "$out/fonts.log" 2>&1
if [[ -f "$d/fonts/STIXTwoMath-Regular.otf" ]]; then mv "$d/fonts/STIXTwoMath-Regular.otf" "$d"; fi
test "$(find "$d/fonts" -name '*.otf' | wc -l)" -eq 8
timeout 90 python3 -B "$prior/measure.py" "$d" time repeat > "$out/wall.csv"
timeout 90 python3 -B "$here/intervals.py" "$d" > "$out/intervals.csv"
python3 -B "$here/summary.py" "$out"
timeout 150 bash notes/verification/2027-01-01-print-restore/check-bundled.sh "$CARGO_TARGET_DIR" "$d"
timeout 150 "$d/article-tests" --test-threads=1
