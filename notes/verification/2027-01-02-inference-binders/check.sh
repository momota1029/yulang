#!/usr/bin/env bash
set -euo pipefail
P=$1
B=notes/verification/2027-01-02-inference-prefix
unset YU_BINDERS YU_CUT YU_CUT_LOG
# Preserve the earlier six client programs and file lists.
sed '/^for mode in base /,$d' "$B/check.sh" >"$P/clients.sh"
source "$P/clients.sh" "$P"
cat > "$P/clients/xy.yu" <<'YU'
use std::stats::*
my bump n = {my $x = n; my $y = 2; &x += $y; &y += $x; $y}
say: mean [bump 3, 7]
YU
cat > "$P/clients/yx.yu" <<'YU'
use std::stats::*
my bump n = {my $y = 2; my $x = n; &y += $x; &x += $y; $x}
say: mean [bump 3, 8]
YU
cat > "$P/clients/fail.yu" <<'YU'
use std::stats::*
my bump n = {my $x = n; my $y = 2; &x += $y; &y += $x; $y}
say: mean [bump "wrong", 7]
YU
order=("$P"/clients/{plain,xy,yx,fail,xy,plain}.yu)
for mode in base plain gate extend verify witness; do
    binary="$P/bench/test"
    export YU_BINDERS=$mode YU_CUT=delta YU_CUT_LOG=1
    if [[ $mode == base ]]; then
        binary="$P/bench/base"
    elif [[ $mode == verify ]]; then
        export YU_BINDERS=extend YU_CUT=verify
    elif [[ $mode == witness ]]; then
        export YU_CUT=verify
    fi
    run_probe() {
        local name=$1
        shift
        timeout 180 "$binary" "$@" >"$P/$mode.$name" 2>"$P/$mode.$name.events"
        cmp "$P/base.$name" "$P/$mode.$name"
    }
    if [[ $mode != base ]];then run_probe check --check;fi
    run_probe focus --focus "${files[@]}" "${files[@]}"
    run_probe extra --focus "${binders[@]}"
    run_probe rename --focus "${binders[1]}" "${binders[2]}" "${binders[1]}"
    run_probe report --report "${files[@]}" "${extra[@]}" "${binders[@]}"
    run_probe order --report "${order[@]}"
    echo "$mode matched"
done
(
    cd "$P"
    sha256sum base.check base.focus base.extra base.rename base.report base.order
    for name in check focus extra rename report order; do
        for m in plain gate extend verify witness; do
            grep -E '^(cut|guard|case|done|skip)( |$)' "$m.$name.events" > "$m.$name.decisions"
            grep -E '^(cut|case|done|skip)( |$)' "$m.$name.events" > "$m.$name.cuts"
            cmp "plain.$name.cuts" "$m.$name.cuts"
        done
        cmp "extend.$name.decisions" "verify.$name.decisions"
        sha256sum "plain.$name.decisions" "extend.$name.decisions"
    done
    sed 's/guard\./plain./' "$OLDPWD/$B/checks.txt" | grep '  ' | sha256sum --check
)
YU_BINDERS=plain YU_CUT=audit YU_CUT_LOG=1 timeout 160 "$P/bench/test" --check >"$P/audit.check" 2>"$P/audit.check.events"
cmp "$P/base.check" "$P/audit.check"
