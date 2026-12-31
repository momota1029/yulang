#!/usr/bin/env bash
# Count executed instructions for a control input in the ordinary runner.
set -euo pipefail
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off
here=$(realpath "$(dirname "$0")")
d=$(realpath "$1")
cpu=$2
runner=$(realpath "$3")
target='*::Program>::invoke'
if [[ ${runner##*/} == run-base ]]; then target='*::Program>::run_with_args*'; fi
log=$(mktemp -d "$d/count.XXXXXXXX")
trap 'rm -r -- "$log"' EXIT
printf '%s\nrun\nend\n' "$d/control/${4:-concat}.yu" | timeout 100 taskset -c "$cpu" valgrind \
    --quiet --tool=callgrind --compress-strings=no --compress-pos=no \
    --toggle-collect="$target" --collect-atstart=no \
    --callgrind-out-file="$log/concat.ir" "$runner" >"$log/out"
grep -qx $'case\tregisters' "$log/out"
test "$(cut -f3 -s "$log/out" | tail -1)" == "${5:-13890}"
python3 -B "$here/concat.py" "$log/concat.ir"
