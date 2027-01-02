#!/usr/bin/env bash
set -euo pipefail
P=$1
dir=$(cd "$(dirname "$0")" && pwd)
source "$dir/fixtures.sh" "$P"
for mode in "${@:2}"; do
    binary="$P/bench/test"
    export YU_BOUNDARY=$mode YU_BINDERS=extend YU_CUT=delta YU_CUT_LOG=1
    if [[ $mode == base ]]; then binary="$P/bench/base"; fi
    if [[ $mode == verify ]]; then export YU_BOUNDARY=split YU_CUT=verify; fi
    probe() {
        local name=$1
        shift
        timeout 185 "$binary" "$@" >"$P/$mode.$name" 2>"$P/$mode.$name.events"
        cmp "$P/base.$name" "$P/$mode.$name"
    }
    if [[ $mode != base ]]; then probe check --check; fi
    if [[ $mode == inspect ]]; then continue; fi
    probe focus --focus "${main[@]}" "${main[@]}"
    probe alias --focus "${edits[@]}"
    probe report --report "${main[@]}" "${extra[@]}" "${binders[@]}"
    probe order --report "${order[@]}"
    probe edits --report "${edits[@]}"
    echo "$mode matched"
done
