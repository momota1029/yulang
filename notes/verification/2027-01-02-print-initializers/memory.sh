#!/usr/bin/env bash
# Use boundaries resolved by intervals.py. Run separately from timings.
set -euo pipefail
d=$(realpath "$1")
export PRINT_RSS=1 SOURCE_DATE_EPOCH=1800000000 YUMARK_FONTS="$d/fonts"
unset YUAMI_CACHE YULANG_CACHE YUMARK_BODY_FONTS YUAMI_STANDARD_HEADERS
cd "$d/input/paper"
echo 'version,point,peak_kib,rss_kib,anonymous_kib,anon_huge_kib'
for version in before after; do
    export XDG_CACHE_HOME="$d/footprint-$version"
    mkdir -m700 "$XDG_CACHE_HOME"
    log="$XDG_CACHE_HOME/gdb"
    timeout 25 taskset -c "${CPU:-8}" gdb -nx -q -batch -iex 'set auto-load off' \
        -x "$d/probe/$version.py" --args "$d/$version" article.yu -o "$XDG_CACHE_HOME/out.pdf" > "$log" 2>&1
    grep -q 'exited normally' "$log"
    cmp "$XDG_CACHE_HOME/out.pdf" "$d/profile-before-paper-0/article.pdf"
    awk -v v="$version" 'BEGIN{OFS=","} /^kib / {print v,$2,$3,$4,$5,$6;n++} END{if(n!=14) exit 1}' "$log"
done
