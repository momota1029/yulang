#!/usr/bin/env bash
# Separate from perf and the timed CLI. Retain uncompressed call-edge names.
set -euo pipefail
d=$(realpath "$1")
version=$2
export YUMARK_FONTS="$d/fonts" SOURCE_DATE_EPOCH=1800000000
unset YUAMI_CACHE YULANG_CACHE YUMARK_BODY_FONTS YUAMI_STANDARD_HEADERS
for doc in paper math; do
    cd "$d/input/$doc"
    export XDG_CACHE_HOME="$d/calls-$version-$doc"
    mkdir -m700 "$XDG_CACHE_HOME"
    id="$XDG_CACHE_HOME/out"
    timeout 70 taskset -c "${CPU:-8}" valgrind --tool=callgrind --compress-strings=no \
        --compress-pos=no --callgrind-out-file="$id.cg" --log-file="$id.log" \
        "$d/$version" article.yu -o "$id.pdf"
    cmp "$id.pdf" "$d/profile-before-$doc-0/article.pdf"
    test -z "$(find "$XDG_CACHE_HOME" -name '*.yuc' -print -quit)"
    grep -E '^events:|^summary:|^totals:' "$id.cg"
done
