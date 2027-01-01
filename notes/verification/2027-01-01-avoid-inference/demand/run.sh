#!/usr/bin/env bash
set -euo pipefail
out=$1
tmp=$2
cd "$tmp/source"
export CARGO_TARGET_DIR="$tmp/target" CARGO_PROFILE_DEV_DEBUG=0
export YUAMI_CACHE=off YULANG_CACHE=off YUAMI_WIDE_PROBE=1
export YUAMI_WORKLOAD="$tmp/inputs" RUST_MIN_STACK=33554432 LC_ALL=C.UTF-8
ulimit -s 32768
python3 -B notes/verification/2026-12-31-main-inference/programs.py "$tmp/inputs"
cargo build --locked -j3 -p yu-core --features syntax --example inference_work > "$out/build.log" 2>&1
files=(examples/{stats/stationarity,stats/regression,bioc/pcatools,21_streaming_fit,22_variable_fit}.yu
      examples/{0[1-9],1[0-9],20,23}_*.yu tools/script-time/{dense,mix,poly,sum}.yu)
for label in algebra branches tuples records projections calls arrows callbacks callbacks2 choices maps processors strings2; do
    files+=("$tmp/inputs/$label.yu")
done
[[ ${#files[@]} -eq 43 ]]
unset RUN_ENTRY
for mode in check run; do
    if [[ $mode == run ]]; then export RUN_ENTRY=1; fi
    "$CARGO_TARGET_DIR/debug/examples/inference_work" "${files[@]}" 2> "$out/$mode.events"
    gzip "$out/$mode.events"
done
