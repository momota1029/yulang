#!/usr/bin/env bash
# Follow up on the non-recursive account updates using both linked counters.
set -euo pipefail
export YUAMI_CACHE=off YULANG_CACHE=off
d=$1
for mode in base final; do
    folder=$d
    if [[ $mode == final ]]; then folder=$d/end; fi
    file=$folder/$mode-bank
    valgrind --quiet --tool=callgrind --callgrind-out-file="$file.cg" \
        "$folder/$mode-count" "$d/control/bank.yu" >"$file.out"
    callgrind_annotate --auto=no --inclusive=yes --tree=calling --threshold=100 \
        "$file.cg" >"$file.ir"
    count=$(awk '/ \* .*:count::measured/ {gsub(",","",$1); print $1}' "$file.ir")
    [[ $count =~ ^[0-9]+$ ]]
    cmp "$file.out" "$d/combined/cases/daily-bank.out"
    printf 'bank\t%s\t%s\t%s\n' "$mode" "$count" "$(cat "$file.out")" >>"$d/instructions.tsv"
done
