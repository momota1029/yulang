#!/usr/bin/env bash
# Observe instruction counts separately from native timings.
set -euo pipefail
d=$(realpath "$1")
out=$(realpath "$2")
cpu=$3
v=$4
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off
log=$d/short-$v
{
    for case in offset shared; do
        echo "$d/cases/$case.yu"
        for i in {1..17}; do echo run; done
        echo end
    done
} | timeout 105 taskset -c "$cpu" valgrind --quiet --tool=callgrind \
        '--dump-after=*run_with_args*' \
        --callgrind-out-file="$log.ir" "$d/run-$v" >"$log.log"
for case in offset shared; do
    for i in {1..17}; do cat "$d/cases/$case.out"; done
done | cmp - <(awk -F '\t' 'NF==3 {print $3}' "$log.log")
printf 'case\trun\tportable\tlocal\tbuild\n' >"$out/small-$v.tsv"
for n in 17 34; do
    name=offset
    if [[ $n == 34 ]]; then name=shared; fi
    callgrind_annotate --inclusive=yes --tree=calling --auto=no --threshold=100 "$log.ir.$n" |
    awk -v name="$name" '
        / \* / {
            gsub(",","",$1)
            if ($0 ~ /::Program>::run_with_args/) total += $1
            if ($0 ~ /::ssa::portable::run /) portable += $1
            if ($0 ~ /::Machine<false>>::run_local /) local += $1
            if ($0 ~ /::stateful::lower::build /) build += $1
        }
        END {
            if (total == 0) exit 1
            printf "%s\t%d\t%d\t%d\t%d\n",name,total,portable,local,build
        }
    ' >>"$out/small-$v.tsv"
done
