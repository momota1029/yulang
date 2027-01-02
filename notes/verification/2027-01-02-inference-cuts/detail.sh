#!/usr/bin/env bash
# Separate diagnostic build. No timing.
set -euo pipefail
P=$1
dir=$(cd "$(dirname "$0")" && pwd)
N=notes/verification
mkdir -p "$P/bench"
python3 -B "$dir/observe.py" "$P/trace"
python3 -B "$dir/detail.py" "$P/trace"
cp "$N/2026-12-31-propagation/compare.py" "$P/bench/"
python3 -B "$N/2027-01-02-inference-ready/worker.py" >"$P/bench/probe.rs"
cd "$P/trace"
timeout 480 cargo build --locked -j6 -p yu-core --lib --features syntax
python3 -B "$P/bench/compare.py" --link "$P/build/debug" "$P/bench/detail"
files=(examples/{stats/stationarity,stats/regression,bioc/pcatools}.yu)
YU_CUT=audit YU_CUT_LOG=1 timeout 180 "$P/bench/detail" --focus "${files[@]}" "${files[@]}" >"$P/detail.types" 2>"$P/detail.events"
