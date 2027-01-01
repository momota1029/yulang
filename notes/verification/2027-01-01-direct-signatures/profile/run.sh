#!/usr/bin/env bash
set -euo pipefail
D=$(cd "$(dirname "$0")"; pwd)
T=$(mktemp -d /tmp/yu-census-XXXXXXXX)
trap 'rm -r -- "$T"' EXIT
rev=b634615622f789a4083979f01fdacb7135ddb455
export CARGO_TARGET_DIR="$T/target" CARGO_PROFILE_DEV_DEBUG=0 YUAMI_CACHE=off YULANG_CACHE=off YUAMI_WIDE_PROBE=1
export YUAMI_WORKLOAD="$T/inputs" RUST_MIN_STACK=33554432 LC_ALL=C.UTF-8
ulimit -s 32768
[[ ! -d "$T/target" && ! -d "$T/inputs" ]]
mkdir "$T/source"
git archive "$rev" | tar xf - -C "$T/source"
cd "$T/source"
python3 -B notes/verification/2027-01-01-inference-strategy/survey_trace.py "$T/source"
python3 -B "$D/augment.py" "$T/source"
python3 -B notes/verification/2026-12-31-main-inference/programs.py "$T/inputs"
cargo build --locked -j3 -p yu-core --features syntax --example observe_solver >"$T/build.log" 2>&1
files=(examples/{stats/stationarity,stats/regression,bioc/pcatools,21_streaming_fit,22_variable_fit}.yu
  examples/{0[1-9],1[0-9],20,23}_*.yu tools/script-time/{dense,mix,poly,sum}.yu)
for label in algebra branches tuples records projections calls arrows callbacks callbacks2 choices maps processors strings2; do
  files+=("$T/inputs/$label.yu")
done
[[ ${#files[@]} -eq 43 ]]
"$CARGO_TARGET_DIR/debug/examples/observe_solver" "${files[@]}" >"$T/check" 2>"$T/events"
gzip -f "$T/events"
python3 -B "$D/report.py" "$T/events.gz"
