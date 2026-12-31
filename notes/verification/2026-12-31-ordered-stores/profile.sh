#!/usr/bin/env bash
set -euo pipefail
d=$(realpath "$1")
out=$(realpath "$2")
cpu=$3
v=$4
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off
printf 'case\tfirst_run\tlocal\tssa_plan\tssa_run\texpand\tcopy\tchecked_loop\n' >"$out/counts-$v.tsv"
for task in paired overlap dual four suspend read snapshot offset bfs; do
    log=$d/$task-$v
    timeout 110 taskset -c "$cpu" valgrind --quiet --tool=callgrind \
        --callgrind-out-file="$log.ir" "$d/count-$v" "$d/cases/$task.yu" >"$log.answer"
    cmp "$log.answer" "$d/cases/$task.out"
    callgrind_annotate --inclusive=yes --tree=calling --auto=no --threshold=100 "$log.ir" >"$log.txt"
    awk -v task="$task" '
        / \* / {
            gsub(",","",$1)
            if ($0 ~ /:count::measured::/) total += $1
            if ($0 ~ /::checked_loop /) checked += $1
            if ($0 ~ /::ssa_plan /) plan += $1
            if ($0 ~ /::local_range /) local += $1
            if ($0 ~ /::fill::Fill>::take_words /) expand += $1
            if ($0 ~ /::value::V>::copy_int_words /) copy += $1
            if ($0 ~ /ssa::portable::run /) run += $1
        }
        END {
            if (total == 0) exit 1
            printf "%s\t%d\t%d\t%d\t%d\t%d\t%d\t%d\n",task,total,local,plan,run,expand,copy,checked
        }
    ' "$log.txt" >>"$out/counts-$v.tsv"
done
cat "$out/counts-$v.tsv"
