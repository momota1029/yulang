#!/usr/bin/env bash
# Replay effects in the script VM, opting into the root observer.
set -euo pipefail
d=$(realpath "$1")
shift
export YUAMI_CACHE=off YULANG_CACHE=off
ulimit -s 65536
for name in 10_effect_handler playground/record-choice playground/step-search; do
    echo "$name"
    target="$d/${name##*/}"
    for bin in "$@"; do
        timeout 35 taskset -c 2 "$d/$bin" run --depth 65536 --print-roots "examples/$name.yu" 2>&1 >"$target.out"
        if [[ "$bin" == diagnostic/debug/yuami ]]; then
            cp "$target.out" "$target.expected"
            cat "$target.out"
        else
            cmp "$target.out" "$target.expected"
        fi
    done
done
