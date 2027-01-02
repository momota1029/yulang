#!/usr/bin/env bash
# Call from the root of the same revision as the archive.
set -euo pipefail
P=$1
unset YU_CUT YU_CUT_LOG
mkdir -p "$P/clients"
cat > "$P/clients/capture.yu" <<'YU'
use std::stats::methods::*
my read x = x + seed
my seed = {say 37; 2+4}
say: read 2
YU
cat > "$P/clients/error.yu" <<'YU'
use std::stats::methods::*
my read x = x + seed
my seed = {say 37; 2+4}
say: read "bad"
YU
cat > "$P/clients/change.yu" <<'YU'
use std::stats::methods::*
my read x = x + seed
my seed = {say 38; 1.5}
say: read 2
YU
files=(examples/{stats/stationarity,stats/regression,bioc/pcatools}.yu)
probe=( "${files[@]}" "${files[@]}" )
for mode in base audit guard; do
    binary="$P/bench/test"
    if [[ $mode == base ]]; then binary="$P/bench/base"; fi
    YU_CUT=$mode YU_CUT_LOG=1 timeout 90 "$binary" --focus "${probe[@]}" >"$P/$mode.types" 2>"$P/$mode.events"
    cmp "$P/base.types" "$P/$mode.types"
done
YU_CUT=guard timeout 120 "$P/bench/test" --check >"$P/guard.check"
cmp "$P/base.check" "$P/guard.check"
for mode in base guard; do
    binary="$P/bench/test"
    if [[ $mode == base ]]; then binary="$P/bench/base"; fi
    YU_CUT=$mode YU_CUT_LOG=1 timeout 180 "$binary" --report "${files[@]}" "$P"/clients/{capture,change,error}.yu >"$P/$mode.report" 2>"$P/$mode.report.events"
done
cmp "$P/base.report" "$P/guard.report"
(cd "$P" && sha256sum base.check base.types base.report)
