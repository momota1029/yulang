#!/usr/bin/env bash
# Count instructions inside the first execution of each fold and the wide loop.
set -euo pipefail
d=$(realpath "$1")
bin=$(realpath "$2")
cpu=$3
tmp=$(mktemp -d "$d/columns.XXXXXXXX")
if [[ -n ${4:-} ]]; then
    detail=$(realpath "$4")
    printf 'case\tir\tmemset_ir\n' >"$detail"
fi
cd "$tmp"
printf 'case\tir\tanswer\n'
for file in "$d/sizes/"n{003,016,017,128,256,257} "$d/repeated/wide"; do
    printf 'run\t%s\n' "$file" | timeout 100 taskset -c "$cpu" valgrind --quiet \
        --tool=callgrind --collect-atstart=no --toggle-collect='*::Program>::invoke' \
        --callgrind-out-file=run.ir "$bin" >out
    cmp "$file.out" <(cut -f3 out)
    ir=$(awk '/^summary: /{print $2}' run.ir)
    test "$ir" -gt 0
    if [[ -n ${detail:-} && ${file##*/} =~ ^n(003|256)$ ]]; then
        count=$(LC_ALL=C callgrind_annotate --threshold=100 --auto=no run.ir |
            awk '/:__memset_/ {gsub(/,/, "", $1); n+=$1} END {print n+0}')
        printf '%s\t%s\t%s\n' "${file##*/}" "$ir" "$count" >>"$detail"
    fi
    printf '%s\t%s\t%s\n' "${file##*/}" "$ir" "$(cat "$file.out")"
done
