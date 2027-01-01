#!/usr/bin/env bash
# Limit output to direct self samples. An inlined function can disappear.
set -euo pipefail
d=$1
shift
printf 'version\trun\tsamples\tliteral_self\n'
for v in "$@"; do
    for i in 1 2 3; do
        awk -v v="$v" -v i="$i" '
            BEGIN { OFS="\t"; value="-" }
            /^# Samples:/ { samples=$3 }
            /vm::select::literal$/ { value=$1 }
            END { print v,i,samples,value }
        ' "$d/$v.$i.perf"
    done
done
