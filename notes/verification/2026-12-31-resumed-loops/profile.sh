#!/usr/bin/env bash
set -euo pipefail
d=$(realpath "$1")
out=$(realpath "$2")
cpu=$3
v=$4
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off
printf 'case\tfirst_run\trun_local\tpatch\tsend\n' >"$out/counts-$v.tsv"
for name in init twice2 split3 every1; do
    log=$d/$name-$v
    src=$d/branches/cases/$name
    if [[ $name == init ]]; then src=$d/cases/$name; fi
    timeout 100 taskset -c "$cpu" valgrind --quiet --tool=callgrind \
        --callgrind-out-file="$log.ir" "$d/count-$v" "$src.yu" >"$log.answer"
    cmp "$log.answer" "$src.out"
    callgrind_annotate --inclusive=yes --tree=calling --auto=no --threshold=100 "$log.ir" >"$log.txt"
    awk -v name="$name" '
        / \* / {
            gsub(",","",$1)
            if ($0 ~ /:count::measured::/) total += $1
            if ($0 ~ /::machine::Machine<false>>::run_local /) local += $1
            if ($0 ~ /::machine::Machine<false>>::patch /) patch += $1
            if ($0 ~ /::machine::Machine<false>>::send /) send += $1
        }
        END {
            if (total == 0) exit 1
            printf "%s\t%d\t%d\t%d\t%d\n",name,total,local,patch,send
        }
    ' "$log.txt" >>"$out/counts-$v.tsv"
done
cat "$out/counts-$v.tsv"
