#!/usr/bin/env bash
# Measure a CLI restart from the checked output prepared in replay.sh.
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
    valgrind --tool=cachegrind --cache-sim=yes --branch-sim=yes --cachegrind-out-file="$id.branch.cg" \
        --log-file="$id.branch.cglog" "$id" article.yu -o "$id-branch.pdf"
    cmp "$id-branch.pdf" "$d/before-math.pdf"
    test "$(stat -c %Y "${cache[0]}")" = 1000000000
    echo "$v"
    grep -E '^(desc|events|summary):' "$id.branch.cg"
    cg_annotate --show=Ir,Bc,Bcm,Bi,Bim --threshold=0.05 --auto=no "$id.branch.cg" |
        grep -E '::(copy_integer|copy_scalar|copy_other_scalar|Selection>::execute)([[:space:]]|$)'
done
