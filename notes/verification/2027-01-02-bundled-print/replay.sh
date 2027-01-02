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
base=d6b8f228056920cec12128da3e802d9e6ada7101
change=$(git log -1 --format=%H --diff-filter=A HEAD -- "$here/replay.sh")
test -n "$change"
git archive "$base" | tar xf - -C "$d/old"
git archive "$base" | tar xf - -C "$d/new"
git diff "$change^" "$change" -- crates/yu-core | git -C "$d/new" apply -
(
    cd "$d/old"
    args=(--locked --release -p yu-core --features syntax,pdf)
    cargo build "${args[@]}" --bin yuami --example standard_headers
    cp "$CARGO_TARGET_DIR/release/yuami" "$d/plain"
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
python3 -B "$here/records.py" "$d" > "$out/records.csv"
node web/playground/scripts/yumark-fonts.mjs "$d/fonts" > "$out/fonts.log" 2>&1
if [[ -f "$d/fonts/STIXTwoMath-Regular.otf" ]]; then mv "$d/fonts/STIXTwoMath-Regular.otf" "$d"; fi
test "$(find "$d/fonts" -name '*.otf' | wc -l)" -eq 8
for stage in plain before after; do
    timeout 95 python3 -B "$here/measure.py" "$d" calls "$stage" > "$d/check-$stage.csv"
done
awk 'FNR>1 || NR==1' "$d"/check-{plain,before,after}.csv > "$out/calls.csv"
timeout 120 python3 -B "$here/measure.py" "$d" time primary > "$out/primary.csv"
if [[ -n "${SECOND_CPU:-}" ]]; then
    CPU="$SECOND_CPU" timeout 120 python3 -B "$here/measure.py" "$d" time secondary > "$out/secondary.csv"
fi
if [[ -n "${REPEAT:-}" ]]; then
    timeout 110 python3 -B "$here/measure.py" "$d" time repeat > "$out/repeat.csv"
fi
python3 -B "$here/summary.py" "$out"
timeout 150 bash notes/verification/2027-01-01-print-restore/check-bundled.sh "$CARGO_TARGET_DIR" "$d"
timeout 150 "$d/article-tests" --test-threads=1
