#!/usr/bin/env bash
# A fixed two-level cache model for the 32-equation CLI, separate from timings.
set -euo pipefail
d=$(realpath "$1")
shift
unset YUAMI_CACHE YULANG_CACHE YUMARK_BODY_FONTS YUAMI_STANDARD_HEADERS
export YUMARK_FONTS="$d/fonts" SOURCE_DATE_EPOCH=1800000000
cd "$d/input/math"
for version in "$@"; do
    export XDG_CACHE_HOME="$d/locality-$version"
    mkdir -m700 "$XDG_CACHE_HOME"
    id="$XDG_CACHE_HOME/out"
    timeout 65 taskset -c "${CPU:-8}" valgrind --tool=cachegrind --cache-sim=yes \
        --I1=32768,8,64 --D1=49152,12,64 --LL=16777216,16,64 --branch-sim=no \
        --cachegrind-out-file="$id.cg" --log-file="$id.log" \
        "$d/$version" article.yu -o "$id.pdf"
    cmp "$id.pdf" "$d/profile-before-math-0/article.pdf"
    test -z "$(find "$XDG_CACHE_HOME" -name '*.yuc' -print -quit)"
    grep -E '^(desc|events|summary):' "$id.cg"
done
