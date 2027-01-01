#!/usr/bin/env bash
# The two customized articles are prepared by custom.py. Always verify the same output.
set -euo pipefail
ulimit -s 65536
d=$(realpath "$1")
export YUMARK_FONTS="$d/fonts" SOURCE_DATE_EPOCH=1800000000
unset YUAMI_CACHE YULANG_CACHE YUAMI_STANDARD_HEADERS YUMARK_BODY_FONTS
printf 'case\tmode\tversion\tIr\n'
for doc in paper math; do
    cd "$d/custom/$doc"
    if [[ $doc == paper ]]; then
        modes=(off)
    else
        modes=(cold same)
    fi
    for mode in "${modes[@]}"; do
        for version in before after; do
            export XDG_CACHE_HOME="$d/ir-$doc-$version"
            id="$d/$doc-$mode-$version"
            if [[ $mode != same ]]; then mkdir -m700 "$XDG_CACHE_HOME"; fi
            if [[ $mode == off ]]; then export YUAMI_CACHE=off; else unset YUAMI_CACHE; fi
            valgrind --tool=cachegrind --cache-sim=no --branch-sim=no --cachegrind-out-file="$id.cg" \
                --log-file="$id.log" "$d/yuami-$version" article.yu -o "$id.pdf"
            cmp article.pdf "$id.pdf"
            files=("$XDG_CACHE_HOME"/yulang/checked/*.yuc)
            case $mode in
                off) test ! -e "${files[0]}" ;;
                cold) test -f "${files[0]}"; touch -d @1000000000 "${files[0]}" ;;
                same) test "$(stat -c %Y "${files[0]}")" = 1000000000 ;;
            esac
            grep -q '^events: Ir$' "$id.cg"
            printf '%s\t%s\t%s\t%s\n' "$doc" "$mode" "$version" "$(awk '/^summary: /{print $2}' "$id.cg")"
        done
    done
done
