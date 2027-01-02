#!/usr/bin/env bash
# Compare both the observable results and the choices made before publishing.
set -euo pipefail
P=$1
unset YU_CUT YU_CUT_LOG
mkdir -p "$P/clients"
cat > "$P/clients/plain.yu" <<'YU'
use std::stats::*
say: mean [4, 6]
YU
cat > "$P/clients/first.yu" <<'YU'
use std::stats::*
my bump n = {my $x = n; &x = $x+1; $x}
say: mean [bump 3, 6]
YU
cat > "$P/clients/other.yu" <<'YU'
use std::stats::*
my bump n = {my $y = n; &y = $y+1; $y}
say: mean [bump 5, 6]
YU
cat > "$P/clients/capture.yu" <<'YU'
use std::stats::methods::*
my read x = x + seed
my seed = {say 37; 2+4}
say: read 2
YU
cat > "$P/clients/change.yu" <<'YU'
use std::stats::methods::*
my read x = x + seed
my seed = {say 38; 1.5}
say: read 2
YU
cat > "$P/clients/error.yu" <<'YU'
use std::stats::methods::*
my read x = x + seed
my seed = {say 37; 2+4}
say: read "bad"
YU
files=(examples/{stats/stationarity,stats/regression,bioc/pcatools}.yu)
extra=("$P"/clients/{capture,change,error}.yu)
binders=("$P"/clients/{plain,first,other,plain}.yu)
for mode in base guard verify delta; do
    binary="$P/bench/test"
    if [[ $mode == base ]]; then
        binary="$P/bench/base"
    else
        YU_CUT=$mode YU_CUT_LOG=1 timeout 130 "$binary" --check >"$P/$mode.check" 2>"$P/$mode.check.events"
        cmp "$P/base.check" "$P/$mode.check"
    fi
    run_probe() {
        local name=$1
        shift
        YU_CUT=$mode YU_CUT_LOG=1 timeout 180 "$binary" "$@" >"$P/$mode.$name" 2>"$P/$mode.$name.events"
        cmp "$P/base.$name" "$P/$mode.$name"
    }
    run_probe focus --focus "${files[@]}" "${files[@]}"
    run_probe extra --focus "${binders[@]}"
    run_probe rename --focus "${binders[1]}" "${binders[2]}" "${binders[1]}"
    run_probe report --report "${files[@]}" "${extra[@]}" "${binders[@]}"
    echo "$mode matched"
done
(
    cd "$P"
    sha256sum base.check base.focus base.extra base.rename base.report
    for name in check focus extra rename report; do
        for m in guard verify delta; do
            grep -E '^(cut|guard|case|done|skip)( |$)' "$m.$name.events" > "$m.$name.decisions"
            cmp "guard.$name.decisions" "$m.$name.decisions"
        done
        sha256sum "guard.$name.decisions"
    done
)
