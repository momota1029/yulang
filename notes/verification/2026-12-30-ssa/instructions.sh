#!/usr/bin/env bash
# Distinguish instruction count changes from scheduling variance.
set -euo pipefail
export YUAMI_CACHE=off YULANG_CACHE=off
here=$(realpath "$(dirname "$0")")
trial=$here/../2026-12-30-architecture-trials
link=notes/verification/2026-12-29-word-counts/link.sh
d=$1
shift
printf 'case\tengine\tIr\tanswer\n' >"$d/instructions.tsv"
for entry in "$@"; do
    label=${entry%%=*}
    bin=${entry#*=}
    bash "$link" "$trial/count.rs" "$bin" "$d/$label-count"
    for input in bytes concat bfs log mixed_2048; do
        folder=control
        if [[ $input == mixed_2048 ]]; then folder=selected; fi
        file=$d/$label-$input
        valgrind --quiet --tool=callgrind --callgrind-out-file="$file.cg" \
            "$d/$label-count" "$d/$folder/$input.yu" >"$file.out"
        callgrind_annotate --auto=no --inclusive=yes --tree=calling --threshold=99 \
            "$file.cg" >"$file.ir"
        count=$(awk '/ \* .*:count::measured/ {gsub(",","",$1); print $1}' "$file.ir")
        [[ $count =~ ^[0-9]+$ ]]
        cmp "$file.out" "$d/base-$input.out"
        printf '%s\t%s\t%s\t%s\n' "$input" "$label" "$count" "$(cat "$file.out")" >>"$d/instructions.tsv"
    done
done
