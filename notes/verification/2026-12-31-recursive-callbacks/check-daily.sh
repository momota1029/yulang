#!/usr/bin/env bash
# Follow up in the configurations with a slower median in all four sessions.
set -euo pipefail
export YUAMI_CACHE=off YULANG_CACHE=off
here=$(realpath "$(dirname "$0")")
trial=$here/../2026-12-30-architecture-trials
link=notes/verification/2026-12-29-word-counts/link.sh
d=$1
printf 'case\tengine\tIr\tanswer\n' >"$d/check-daily.tsv"
for mode in base plain before jit; do
    input=log
    expected=52795
    if [[ $mode == before || $mode == jit ]]; then
        input=bank
        expected=5170300
        bin=$2
        if [[ $mode == jit ]]; then bin=$3; fi
        bash "$link" "$trial/count.rs" "$bin" "$d/$mode-count"
    fi
    file=$d/$mode-$input
    valgrind --quiet --tool=callgrind --callgrind-out-file="$file.cg" \
        "$d/$mode-count" "$d/control/$input.yu" >"$file.out"
    callgrind_annotate --auto=no --inclusive=yes --tree=calling --threshold=100 \
        "$file.cg" >"$file.ir"
    count=$(awk '/ \* .*:count::measured/ {gsub(",","",$1); print $1}' "$file.ir")
    [[ $count =~ ^[0-9]+$ && $(cat "$file.out") == "$expected" ]]
    printf '%s\t%s\t%s\t%s\n' "$input" "$mode" "$count" "$expected" >>"$d/check-daily.tsv"
done
