#!/usr/bin/env bash
# Each process measures one compiled program, two fresh VMs.
set -euo pipefail
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off
ulimit -s 65536
d=$(realpath "$1")
out=$(realpath "$2")
cd "$d/cases"
shift 2
for version in "$@"; do
    inputs=(bst build)
    if [[ $version != prior ]]; then inputs+=(replace words4096); fi
    if [[ $d == */checks ]]; then inputs=(log knapsack); fi
    for name in "${inputs[@]}"; do
        file=$d/$version-$name
        printf '%s\nrun\nrun\nend\n' "$name" |
            /usr/bin/time -a -o "$out/meter.tsv" -f "count-$version-$name\t%e\t%x" \
            timeout 75 valgrind --tool=callgrind --quiet --callgrind-out-file="$file.cg" \
                "$d/run-$version" >"$file.out"
        cmp <(sed -n '3,4p' "$file.out"|cut -f3) <(cat "$name.out" "$name.out")
        callgrind_annotate --auto=no --inclusive=yes --tree=calling --threshold=100 \
            "$file.cg" > "$file.ir"
    done
done
