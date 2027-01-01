#!/usr/bin/env bash
# Run from repo root with a directory prepared by replay.sh.
set -euo pipefail
ulimit -s 65536
ulimit -c 0
d=$(realpath "$1")
export YUMARK_FONTS="$d/fonts" SOURCE_DATE_EPOCH=1800000000
unset YUAMI_CACHE YULANG_CACHE YUMARK_BODY_FONTS YUAMI_STANDARD_HEADERS
mkdir "$d/profile"
cd "$d/input/paper"
for version in before after; do
    export XDG_CACHE_HOME="$d/profile/$version"
    mkdir -m700 "$XDG_CACHE_HOME"
    for mode in cold same; do
        id="$d/profile/$version-$mode"
        taskset -c 0 perf record -q -e cpu-clock:u -F 3001 -o "$id.data" -- \
             "$d/yuami-$version" article.yu -o "$id.pdf"
        cmp "$d/profile/before-cold.pdf" "$id.pdf"
        perf report -i "$id.data" --percent-limit 0.5 --stdio --no-children >"$id.perf"
        sed -nE 's/^ +([0-9.]+%) +.*\[\.\] (.*)$/\1 \2/p' "$id.perf" | cut -c1-240 >"$id.txt"
    done
done
