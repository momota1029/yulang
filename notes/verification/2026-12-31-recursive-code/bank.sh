#!/usr/bin/env bash
# Isolate instructions executed inside the second run of the account updates.
set -euo pipefail
export YUAMI_CACHE=off YULANG_CACHE=off
here=$(realpath "$(dirname "$0")")
trial=$here/../2026-12-30-architecture-trials
link=notes/verification/2026-12-29-word-counts/link.sh
d=$1
printf 'engine\tIr\tanswer\n' >"$d/bank.tsv"
for mode in base jit; do
    bin=$2
    if [[ $mode == jit ]]; then bin=$3; fi
    file=$d/$mode-bank
    bash "$link" "$trial/count.rs" "$bin" "$file"
    valgrind --quiet --tool=callgrind --callgrind-out-file="$file.cg" \
        "$file" "$d/control/bank.yu" >"$file.out"
    callgrind_annotate --auto=no --inclusive=yes --tree=calling --threshold=100 \
        "$file.cg" >"$file.ir"
    count=$(awk '/ \* .*:count::measured/ {gsub(",","",$1); print $1}' "$file.ir")
    [[ $count =~ ^[0-9]+$ && $(cat "$file.out") == "5170300" ]]
    printf '%s\t%s\t%s\n' "$mode" "$count" "$(cat "$file.out")" >>"$d/bank.tsv"
done
