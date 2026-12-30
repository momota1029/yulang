#!/usr/bin/env bash
# Observations only. This binary logs per entry, never use it for timing.
set -euo pipefail
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off
exe=$(realpath "$1")
cases=$2
bfs=$3
mkdir "$4"
d=$(realpath "$4")
sed -e '/^my a0_ = clock::now()/d' -e '/^my b0_ = clock::now()/,$d' "$bfs" >"$d/bfs.yu"
printf 'case\tentries\tpc\twidth\tlength\tnext\tout_width\tsuccess\n'
for input in "$d/bfs.yu" "$cases"/*.yu; do
    name=${input##*/}
    name=${name%.yu}
    status=0
    "$exe" run "$input" >"$d/$name.out" 2>"$d/$name.log" || status=$?
    case "$name" in
        division|invalid) test "$status" != 0 ;;
        *) test "$status" = 0 ;;
    esac
    awk -F'\t' '$1=="hit" {sub(/^hit\t/,""); counts[$0]++}
        END {for (s in counts) print counts[s] "\t" s}' "$d/$name.log" |
        sort | awk -v n="$name" '{print n "\t" $0}'
done
