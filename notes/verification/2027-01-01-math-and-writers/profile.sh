#!/usr/bin/env bash
# From the repository root. Profile the actual writer with no embedded program.
set -euo pipefail
ulimit -s 65536
d=$(realpath "$1")
ver=$2
unset YUAMI_CACHE YULANG_CACHE YUAMI_STANDARD_HEADERS YUMARK_BODY_FONTS
export YUMARK_FONTS="$d/fonts" SOURCE_DATE_EPOCH=1800000000
export XDG_CACHE_HOME="$d/profile-$ver"
mkdir -m700 "$XDG_CACHE_HOME"
for doc in paper math; do
    dir="$d/profile/$doc"
    mkdir -p "$dir"
    cp "$d/input/$doc/article.yu" "$dir/article.yu"
    cd "$dir"
    for mode in cold same; do
        id="$d/$ver-$doc-$mode"
        taskset -c 2 perf record -q -e cpu-clock:u -F 3001 -o "$id.data" -- \
            "$d/yuami-$ver" article.yu -o "$id.pdf"
        cmp "$id.pdf" "$d/before-$doc-cold.pdf"
        perf report -i "$id.data" --percent-limit 0.5 --stdio --no-children >"$id.perf"
        sed -nE 's/^ +([0-9.]+%) +.*\[\.\] (.*)$/\1 \2/p' "$id.perf" | cut -c1-240 >"$id.txt"
    done
done
