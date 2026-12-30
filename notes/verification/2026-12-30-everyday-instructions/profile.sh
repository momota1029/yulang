#!/usr/bin/env bash
set -euo pipefail
v2=$(realpath "$1")
runner=$(realpath "$2")
mkdir "$3"
cd "$3"
cpu=$4
shift 4
export YUAMI_CACHE=off YULANG_CACHE=off
ulimit -s 65536
for name in "$@"; do
    if [[ $name == physics ]];then export BENCH_COMPUTE_ONLY=1;else unset BENCH_COMPUTE_ONLY;fi
    sed -e '/^my a0_ = clock::now()/d' -e '/^my b0_ = clock::now()/,$d' "$v2/ev/$name.yu" >"$name.yu"
    printf '%s\n' "$name" run run run observe end |
        taskset -c "$cpu" valgrind --quiet --tool=callgrind --callgrind-out-file="$name.ir" \
            "$runner" >"$name.out"
    awk -F'\t' 'NR==3{v=$3} NR>=3 && NR<=5{if ($3!=v) exit 1; n++} END{if(n!=3)exit 1}' "$name.out"
    callgrind_annotate --threshold=94 --auto=no "$name.ir" >"$name.txt"
    echo "$name $(grep '^totals:' "$name.ir")"
done
