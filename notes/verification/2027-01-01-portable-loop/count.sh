#!/usr/bin/env bash
# Count a single fully checked traversal in the plain executable.
set -euo pipefail
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off
root=$(realpath "$1")
runner=$(realpath "$2")
cpu=$3
target='*::Program>::invoke'
if [[ $runner == */run-past ]]; then target='*::Program>::run_with_args*'; fi
log=$(mktemp -d "$root/count.XXXXXXXX")
trap 'rm -r -- "$log"' EXIT
printf 'case\tinstructions\tappend\tanswer\n'
for name in queue reply feedback captured computed neighbors length append saved origin conditional; do
    printf '%s\nrun\nend\n' "$root/streams/$name.yu" | timeout 60 taskset -c "$cpu" valgrind \
        --quiet --tool=callgrind --compress-strings=no --compress-pos=no \
        "--toggle-collect=$target" --collect-atstart=no \
        --callgrind-out-file="$log/count.ir" "$runner" >"$log/out"
    grep -qx $'case\tregisters' "$log/out"
    answer=$(cut -f3 -s "$log/out" | tail -1)
    test "$answer" = "$(cat "$root/streams/$name.out")"
    awk -v name="$name" -v answer="$answer" '/^summary:/ {total=$2}
        /^fn=.*::block::append::Append>::run/ {append=1}
        END {if (!total) exit 1; printf "%s\t%d\t%d\t%s\n",name,total,append,answer}' "$log/count.ir"
done
