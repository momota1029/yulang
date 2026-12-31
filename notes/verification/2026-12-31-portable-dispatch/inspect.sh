#!/usr/bin/env bash
# Count dynamic instructions in run_with_args independently of the timer.
set -euo pipefail
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off
d=$(realpath "$1")
out=$(realpath "$2")
cpu=$3
v=$4
here=$(realpath "$(dirname "$0")")
log=$d/dispatch-$v
cases=("$d/paths/cases/"*.yu)
{
    for src in "${cases[@]}"; do
        echo "$src"
        for i in {1..17}; do echo run; done
        echo end
    done
} | timeout 260 taskset -c "$cpu" valgrind --quiet --tool=callgrind \
        --dump-instr=yes --compress-pos=no --compress-strings=no \
        '--dump-after=*run_with_args*' \
        --callgrind-out-file="$log.ir" "$d/run-$v" >"$log.log"
for src in "${cases[@]}"; do
    for i in {1..17}; do cat "${src%.yu}.out"; done
done | cmp - <(awk -F '\t' 'NF==3 {print $3}' "$log.log")
read -r start length < <(nm -SC "$d/run-$v" | awk '/::machine::ssa::portable::run$/ {print $1,$2}')
objdump --no-show-raw-insn -M intel --start-address="0x$start" \
    --stop-address="$((16#$start + 16#$length))" -d "$d/run-$v" >"$log.asm"
python3 -B "$here/read.py" "$log" "${cases[@]}" >"$out/dispatch-$v.tsv"
python3 -B "$here/read.py" --first "$log" "${cases[@]}" >"$out/begin-$v.tsv"
