#!/usr/bin/env bash
# Link the cache integration tests directly to the finished CLI under test.
set -euo pipefail
dir=$(realpath "$1")/release
dest=$(realpath "$2")
libs=(-L "dependency=$dir/deps")
for path in "$dir"/build/*/*/out; do libs+=(-L "dependency=$path"); done
tempfile=$(find "$dir" -name 'libtempfile-*.rlib' -print -quit)
test -n "$tempfile"
CARGO_BIN_EXE_yulang="$dir/yulang" rustc --edition 2024 --test --cfg 'feature="pdf"' \
    --extern "tempfile=$tempfile" "${libs[@]}" crates/yu-core/tests/cli_cps/cache.rs -o "$dest/article-tests"
test -x "$dir/yulang"
"$dest/article-tests" --ignored precompiled_articles --test-threads=1
