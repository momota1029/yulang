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
base=106b3e6c1966ba643429b9459c0aeada80424873
change=$(git log -1 --format=%H --diff-filter=A HEAD -- "$here/replay.sh")
test -n "$change"
git archive "$base" | tar xf - -C "$d/old"
git archive "$base" | tar xf - -C "$d/new"
git diff "$change^" "$change" -- crates/yu-core/src/recursive/branch | git -C "$d/new" apply -
if [[ -n "${FIRST:-}" || -n "${SECOND:-}" ]]; then
    git -C "$d/new" apply "$here/second/link.patch"
fi
if [[ -n "${FIRST:-}" ]]; then
    git -C "$d/new" apply "$here/first/extend.patch"
fi
(
    cd "$d/old"
    args=(--locked --release -p yu-core --features syntax,pdf)
    cargo build "${args[@]}" --example standard_headers
    "$CARGO_TARGET_DIR/release/examples/standard_headers" "$d/standard.headers"
    YUAMI_STANDARD_HEADERS="$d/standard.headers" cargo build "${args[@]}" --bin yuami
    cp "$CARGO_TARGET_DIR/release/yuami" "$d/before"
    cp "$CARGO_TARGET_DIR/release/examples/standard_headers" "$d/headers-base"
    bash "$here/frames.sh" "$CARGO_TARGET_DIR" "$d/frames-before"
) > "$out/before.log" 2>&1
(
    cd "$d/new"
    YUAMI_STANDARD_HEADERS="$d/after.headers" bash scripts/release/build-checked.sh --bin yulang
    cp "$CARGO_TARGET_DIR/release/yuami" "$d/after"
    cp "$CARGO_TARGET_DIR/release/examples/standard_headers" "$d/headers-new"
    bash "$here/frames.sh" "$CARGO_TARGET_DIR" "$d/frames-after"
) > "$out/after.log" 2>&1

cd "$d/new"
prior=notes/verification/2027-01-02-bundled-print
probe=notes/verification/2027-01-02-print-inflate
python3 -B "$prior/records.py" "$d" > "$out/records.csv"
node web/playground/scripts/yumark-fonts.mjs "$d/fonts" > "$out/fonts.log" 2>&1
if [[ -f "$d/fonts/STIXTwoMath-Regular.otf" ]]; then mv "$d/fonts/STIXTwoMath-Regular.otf" "$d"; fi
test "$(find "$d/fonts" -name '*.otf' | wc -l)" -eq 8
timeout 90 python3 -B "$prior/measure.py" "$d" time repeat > "$out/wall.csv"
timeout 90 python3 -B "$probe/intervals.py" "$d" > "$out/intervals.csv"
python3 -B "$probe/summary.py" "$out"
timeout 45 python3 -B "$here/frames.py" "$d" > "$out/frames.csv"
python3 -B "$here/summary.py" "$out"
timeout 150 bash notes/verification/2027-01-01-print-restore/check-bundled.sh "$CARGO_TARGET_DIR" "$d"
timeout 150 "$d/article-tests" --test-threads=1
bash "$here/inventory.sh" "$d"
awk -f "$here/inventory.awk" "$d"/inventory-{base,new}.log > "$out/inventory.csv"
