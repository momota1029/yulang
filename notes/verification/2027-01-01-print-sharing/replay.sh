#!/usr/bin/env bash
# From the repository root on Linux, use a new output directory.
set -euo pipefail
ulimit -s 65536
ulimit -c 0
mkdir -- "${1:?output directory}"
out=$(realpath "$1")
work=$(mktemp -d "$out/work.XXXXXXXX")
trap 'rm -r -- "$work"' EXIT
export CARGO_TARGET_DIR="$work/target" CARGO_BUILD_JOBS=4 CARGO_NET_OFFLINE=true
export PYTHONDONTWRITEBYTECODE=1 YUAMI_STANDARD_HEADERS="$work/standard.headers"
unset YUAMI_BUILD_PROFILE
bash scripts/release/build-checked.sh --bin yulang > "$out/build.log" 2>&1
grep '^standard ' "$out/build.log" > "$out/records.txt"
stat -c '%s %n' "$YUAMI_STANDARD_HEADERS" "$CARGO_TARGET_DIR/release/yuami"
node web/playground/scripts/yumark-fonts.mjs "$work/fonts"
timeout 160 taskset -c "${CPU:-2}" python3 "$(dirname "$0")/measure.py" "$work" \
    "$CARGO_TARGET_DIR/release/yuami" > "$out/paired.csv"
tests=(cargo test --locked --offline --release -p yu-core --features syntax,pdf --test cli_cps)
"${tests[@]}" print -- --test-threads=2
"${tests[@]}" precompiled_articles -- --ignored --test-threads=1
bash "$(dirname "$0")/chapters.sh" "$work" "$CARGO_TARGET_DIR/release/yuami" > "$out/chapters.txt"
