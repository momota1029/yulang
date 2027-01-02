#!/usr/bin/env bash
set -euo pipefail
P=$1
H=notes/verification/2027-01-02-inference-binders
# Use the previous client and output suites. The untouched baseline was already
# checked once. Only trace the extend mode of this experiment.
sed '/^for mode in base /,$d' "$H/check.sh" > "$P/fixtures.sh"
source "$P/fixtures.sh" "$P"
for mode in base extend; do
    binary="$P/bench/test"
    export YU_ORIGIN=trace YU_BINDERS=extend YU_CUT=delta YU_CUT_LOG=1
    if [[ $mode == base ]]; then binary="$P/bench/base"; fi
    check_output() {
        local name=$1
        shift
        timeout 180 "$binary" "$@" >"$P/$mode.$name" 2>"$P/$mode.$name.events"
        cmp "$P/base.$name" "$P/$mode.$name"
        if [[ $mode == extend ]]; then
            grep -E '^(cut|guard|case|done|skip)( |$)' "$P/$mode.$name.events" >"$P/$mode.$name.decisions"
        fi
    }
    if [[ $mode == extend ]]; then check_output check --check; fi
    check_output focus --focus "${files[@]}" "${files[@]}"
    check_output extra --focus "${binders[@]}"
    check_output rename --focus "${binders[1]}" "${binders[2]}" "${binders[1]}"
    check_output report --report "${files[@]}" "${extra[@]}" "${binders[@]}"
    check_output order --report "${order[@]}"
done
grep -E '  (base|extend)\.' "$H/checks.txt" > "$P/checks.txt"
(cd "$P" && sha256sum --check checks.txt)
