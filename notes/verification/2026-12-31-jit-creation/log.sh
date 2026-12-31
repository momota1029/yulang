#!/usr/bin/env bash
# Run with the two release executables in the comparison directory.
set -euo pipefail
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off
ulimit -s 65536
d=$(realpath "$1")
out=$(realpath "$2")
cd "$d/control"
for v in base jit; do
    printf 'log\nrun\nrun\nend\n' |
        /usr/bin/time -o "$out/meter.tsv" -a -f "log-$v\t%e\t%x" timeout 90 \
        valgrind --tool=callgrind --quiet --branch-sim=yes --cache-sim=yes \
        --callgrind-out-file="$d/$v.cg" "$d/run-$v" >"$d/$v.out" 2>"$d/$v.cglog"
    callgrind_annotate --auto=no --inclusive=yes --tree=calling --threshold=100 \
        "$d/$v.cg" >"$d/$v.ir"
done
