#!/usr/bin/env bash
# Measure a CLI restart after profile.sh has confirmed a restored job.
set -euo pipefail
d=$(realpath "$1")
shift
unset YUAMI_CACHE YULANG_CACHE YUMARK_BODY_FONTS YUAMI_STANDARD_HEADERS
export YUMARK_FONTS="$d/fonts" SOURCE_DATE_EPOCH=1800000000
cd "$d/input/math"
for v in "$@";do
    export XDG_CACHE_HOME="$d/profile-$v"
    id="$d/$v"
    cache=("$XDG_CACHE_HOME"/yulang/checked/*.yuc)
    test "$(stat -c %Y "${cache[0]}")" = 1000000000
    valgrind --tool=cachegrind --cache-sim=yes --branch-sim=no --cachegrind-out-file="$id.cg" \
        --log-file="$id.cglog" "$id" article.yu -o "$id-ir.pdf"
    cmp "$id-ir.pdf" "$d/before-math.pdf"
    test "$(stat -c %Y "${cache[0]}")" = 1000000000
    echo "$v"
    grep -E '^(desc|events|summary):' "$id.cg"
done
