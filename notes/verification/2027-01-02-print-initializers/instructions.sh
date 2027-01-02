#!/usr/bin/env bash
set -euo pipefail
d=$(realpath "$1")
version=$2
export YUMARK_FONTS="$d/fonts" SOURCE_DATE_EPOCH=1800000000
unset YUAMI_CACHE YULANG_CACHE YUMARK_BODY_FONTS YUAMI_STANDARD_HEADERS
for case in paper math; do
    cd "$d/input/$case"
    export XDG_CACHE_HOME="$d/cg-$version-$case"
    mkdir -m700 "$XDG_CACHE_HOME"
    id="$XDG_CACHE_HOME/out"
    timeout 48 taskset -c "${CPU:-8}" valgrind --tool=cachegrind --cache-sim=no \
        --branch-sim=no --cachegrind-out-file="$id.cg" --log-file="$id.log" \
        "$d/$version" article.yu -o "$id.pdf"
    cmp "$id.pdf" "$d/profile-before-$case-0/article.pdf"
    test -z "$(find "$XDG_CACHE_HOME" -name '*.yuc' -print -quit)"
    echo "$version $case"
    grep -E '^events:|^summary:' "$id.cg"
done
