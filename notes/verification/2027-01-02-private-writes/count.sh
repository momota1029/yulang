#!/usr/bin/env bash
# Run the instrumented CLI from the repository root.
set -euo pipefail
d=$(realpath "$1")
v=notes/verification/2027-01-01-vm-literals
bin="$d/diagnostic/debug/yuami"
ulimit -s 65536
export YUAMI_CACHE=off YULANG_CACHE=off YUMARK_FONTS="$d/fonts" SOURCE_DATE_EPOCH=1800000000
for name in math paper rows fit effects moments tasks pair search; do
    echo "$name"
    case $name in
        math|paper)
            (cd "$d/input/$name"; timeout 120 taskset -c 2 "$bin" article.yu -o "$d/$name-count.pdf" 2>&1)
            continue;;
        rows) file="$v/rows.yu";;
        fit) file=examples/22_variable_fit.yu;;
        effects) file=examples/10_effect_handler.yu;;
        moments) file=examples/15_grouped_moments.yu;;
        tasks) file=examples/23_cooperative.yu;;
        pair) file=examples/playground/record-choice.yu;;
        search) file=examples/playground/step-search.yu;;
    esac
    timeout 70 taskset -c 2 "$bin" run --depth 65536 "$file" 2>&1 >"$d/$name-count.out"
done
