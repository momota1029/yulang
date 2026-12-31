#!/usr/bin/env bash
# Filter out compilation, validation, output checking and thread teardown.
set -euo pipefail
export YUAMI_CACHE=off YULANG_CACHE=off LC_ALL=C
root=$(realpath "$1")
cpu=$2
version=$3
here=$(realpath "$(dirname "$0")")
mkdir -p "$root/trace-$version"
cd "$root/trace-$version"
bin=$root/run-cold-$version
nm -SC "$bin" >symbols
target='*::Program>::run_with_args*'
if grep -Fq '::Program>::invoke' symbols; then target='*::Program>::invoke'; fi
echo 'say: 1' >tiny.yu
echo 1 >tiny.out
files=(tiny ../cases/{init,shared,offset,resume} ../paths/cases/{border,variable91,pair})
for file in "${files[@]}"; do
    printf 'run\t%s\n' "$file" | timeout 90 taskset -c "$cpu" valgrind --quiet --tool=callgrind \
        --dump-instr=yes --compress-strings=no --compress-pos=no \
        --collect-atstart=no --toggle-collect="$target" \
        --callgrind-out-file="${file##*/}.ir" "$bin" >out
    cmp "$file.out" <(cut -f3 out)
done
python3 -B "$here/trace.py" "${files[@]}"
