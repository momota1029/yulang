#!/usr/bin/env bash
# Use the common breakpoints from intervals.py, outside the timed runs.
set -euo pipefail
d=$(realpath "$1")
export PRINT_RSS=1 SOURCE_DATE_EPOCH=1800000000 YUMARK_FONTS="$d/fonts"
unset YUAMI_CACHE YULANG_CACHE YUMARK_BODY_FONTS YUAMI_STANDARD_HEADERS
echo 'case,version,point,peak_kib,rss_kib,anonymous_kib,anon_huge_kib'
for doc in paper math; do
    cd "$d/input/$doc"
    for version in before after; do
        export XDG_CACHE_HOME="$d/footprint-$doc-$version"
        mkdir -m700 "$XDG_CACHE_HOME"
        log="$XDG_CACHE_HOME/gdb"
        timeout 25 taskset -c "${CPU:-8}" gdb -nx -q -batch -iex 'set auto-load off' \
            -x "$d/boundaries/$version.py" --args "$d/$version" article.yu -o "$XDG_CACHE_HOME/out.pdf" > "$log" 2>&1
        grep -q 'exited normally' "$log"
        cmp "$XDG_CACHE_HOME/out.pdf" "$d/profile-before-$doc-0/article.pdf"
        awk -v d="$doc" -v v="$version" 'BEGIN{OFS=","} /^kib / {print d,v,$2,$3,$4,$5,$6;n++} END{if(n!=10) exit 1}' "$log"
    done
done
