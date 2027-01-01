#!/usr/bin/env bash
set -euo pipefail
ulimit -s 65536
d=$(realpath "$1")
cd "$d"
# Resolve standard headers and ordinary source paths relative to the fixed baseline.
cd baseline
cases=(lib/std/yumark/typeset.yu lib/std/stats/methods.yu lib/std/mark/js.yu
       "$d/input/"{bindings,partial,latin,japanese,formulas,draft}.yu "$d/input/short/article.yu")
printf 'trial\tversion\tpath\tbytes\terrors\trepetitions\tns\n'
for trial in 0 1 2 3; do
    versions=(old new)
    if (( trial % 2 )); then versions=(new old); fi
    for version in "${versions[@]}"; do
        taskset -c "$2" "$d/parse-$version" 12 "${cases[@]}" |
            sed -e "s|$d/input/||g" -e "s/^/$trial\t$version\t/"
    done
done
