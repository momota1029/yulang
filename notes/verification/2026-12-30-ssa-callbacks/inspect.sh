#!/usr/bin/env bash
# Distinguish instruction count changes from scheduling variance.
set -euo pipefail
export YUAMI_CACHE=off YULANG_CACHE=off
d=$1
printf 'case\tengine\tIr\tanswer\n' >"$d/followup.tsv"
for label in base plain; do
    for input in wordcount real length pair_tail; do
        folder=cases
        if [[ $input == wordcount ]]; then folder=control; fi
        file=$d/$label-$input
        valgrind --quiet --tool=callgrind --callgrind-out-file="$file.cg" \
            "$d/$label-count" "$d/$folder/$input.yu" >"$file.out"
        callgrind_annotate --auto=no --inclusive=yes --tree=calling --threshold=99 \
            "$file.cg" >"$file.ir"
        count=$(awk '/ \* .*:count::measured/ {gsub(",","",$1); print $1}' "$file.ir")
        [[ $count =~ ^[0-9]+$ ]]
        cmp "$file.out" "$d/base-$input.out"
        printf '%s\t%s\t%s\t%s\n' "$input" "$label" "$count" "$(cat "$file.out")" >>"$d/followup.tsv"
    done
done
