#!/usr/bin/env bash
# Reopen exactly the same saved document with a newer compiler.
set -euo pipefail
d=$(realpath "$1")
ulimit -s 65536
unset YUAMI_CACHE YULANG_CACHE YUMARK_BODY_FONTS
export XDG_CACHE_HOME="$d/upgrade" YUMARK_FONTS="$d/fonts" SOURCE_DATE_EPOCH=1800000000
mkdir -m700 "$XDG_CACHE_HOME"
cd "$d/input/paper"
for run in before after reused; do
    binary=$run
    if [[ $run == reused ]]; then binary=after; fi
    "$d/yuami-$binary" article.yu -o "$XDG_CACHE_HOME/$run.pdf" >"$XDG_CACHE_HOME/$run.out" 2>"$XDG_CACHE_HOME/$run.err"
    files=("$XDG_CACHE_HOME"/yulang/checked/*.yuc)
    test "${#files[@]}" -eq 1
    file=${files[0]}
    case $run in
        before) test "$(head -c8 "$file")" = YUPRINT7 ;;
        after) test "$(head -c8 "$file")" = YUPRINT8 ;;
        reused) test "$(stat -c %Y "$file")" = 1000000000 ;;
    esac
    for ext in pdf out err; do cmp "$XDG_CACHE_HOME/$run.$ext" "$XDG_CACHE_HOME/before.$ext"; done
    touch -d @1000000000 "$file"
done
