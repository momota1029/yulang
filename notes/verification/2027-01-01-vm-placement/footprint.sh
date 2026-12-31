#!/usr/bin/env bash
# No timing. Include startup and checking, restrict the address count to the executable.
set -euo pipefail
here=$(realpath "$(dirname "$0")")
d=$(realpath "$1")
v=$2
label=$3
export YUAMI_CACHE=off YULANG_CACHE=off
tmp=$(mktemp -d "$d/trace.XXXXXXXX")
trap 'rm -r -- "$tmp"' EXIT
printf 'case\tbinary\texe_ir\tunique_pc\tlines64\tpages4k\n'
for name in paths/pair paths/resume cases/overlap repeated/fold; do
    for binary in yuami yuami-"$label"; do
        exe=$d/$v/$binary
        timeout 90 taskset -c "$4" valgrind --quiet --tool=callgrind --compress-strings=no \
            --compress-pos=no --dump-instr=yes --callgrind-out-file="$tmp/raw" \
            "$exe" run "$d/inputs/$name.yu" >"$tmp/out"
        cmp "$d/inputs/$name.out" "$tmp/out"
        printf '%s\t%s\t' "${name#*/}" "$binary"
        python3 -B "$here/footprint.py" "$exe" "$tmp/raw"
    done
done
