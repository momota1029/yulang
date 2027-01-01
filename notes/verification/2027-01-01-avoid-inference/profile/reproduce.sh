#!/usr/bin/env bash
# Run from the repository root, specifying a new output directory.
set -euo pipefail
scripts=$(cd "$(dirname "$0")"; pwd)
rev=9bfdfa942a5f7d3253d12921233c4c5d3f157758
mkdir "${1:?new output directory required}"
out=$(cd "$1"; pwd)
tmp=$(mktemp -d "$out/build-XXXXXXXX")
trap 'rm -r -- "$tmp"' EXIT
mkdir "$tmp/source"
git archive "$rev" | tar xf - -C "$tmp/source"
python3 -B "$scripts/instrument.py" "$tmp/source"
export CARGO_TARGET_DIR="$tmp/target" CARGO_PROFILE_DEV_DEBUG=0
export YUAMI_CACHE=off YULANG_CACHE=off YUAMI_WIDE_PROBE=1
export YUAMI_WORKLOAD="$tmp/inputs" RUST_MIN_STACK=33554432 LC_ALL=C.UTF-8
ulimit -s 32768
(
    cd "$tmp/source"
    python3 -B notes/verification/2026-12-31-main-inference/programs.py "$tmp/inputs"
    cargo build --locked -j3 -p yu-core --features syntax --example inference_work > "$out/build.log" 2>&1
    files=(examples/{stats/stationarity,stats/regression,bioc/pcatools,21_streaming_fit,22_variable_fit}.yu
      examples/{0[1-9],1[0-9],20,23}_*.yu tools/script-time/{dense,mix,poly,sum}.yu)
    for label in algebra branches tuples records projections calls arrows callbacks callbacks2 choices maps processors strings2; do
        files+=("$tmp/inputs/$label.yu")
    done
    [[ ${#files[@]} -eq 43 ]]
    "$CARGO_TARGET_DIR/debug/examples/inference_work" "${files[@]}" > "$out/check" 2> "$out/events"
)
gzip "$out/events"
python3 -B "$scripts/read.py" "$out"
