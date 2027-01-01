#!/usr/bin/env bash
# The caller owns this work directory and removes it after both sides.
set -euo pipefail
runner=$(cd "$(dirname "$0")" && pwd)
base=notes/verification/2026-12-31-main-inference
tmp=$1
side=$2
rev=$3
[[ $tmp = /* && -d $tmp && ( $side = control || $side = final ) ]]
mkdir -p "$tmp/tmp"
export YUAMI_CACHE=off YULANG_CACHE=off YUAMI_WIDE_PROBE=1
export YUAMI_WORKLOAD="$tmp/inputs" RUST_MIN_STACK=33554432 LC_ALL=C.UTF-8
unset CARGO_INCREMENTAL
export TMPDIR="$tmp/tmp" CARGO_TARGET_DIR="$tmp/target" CARGO_PROFILE_DEV_DEBUG=0
ulimit -s 32768
if [[ $side = control ]]; then
    python3 -B "$base/programs.py" "$tmp/inputs"
    python3 -B "$runner/cases.py" "$tmp/extra"
fi
files=(examples/{stats/stationarity,stats/regression,bioc/pcatools,21_streaming_fit,22_variable_fit}.yu
  examples/{0[1-9],1[0-9],20,23}_*.yu tools/script-time/{dense,mix,poly,sum}.yu)
for label in algebra branches tuples records projections calls arrows callbacks callbacks2 choices maps processors strings2; do
    files+=("$tmp/inputs/$label.yu")
done
[[ ${#files[@]} = 43 ]]
tree=$(mktemp -d "$tmp/archive-$side-XXXXXXXX")
trap 'rm -r -- "$tree"' EXIT
git archive "$rev" | tar -x -C "$tree"
python3 -B "$runner/instrument.py" "$tree"
(cd "$tree" && nice -n 10 cargo build --quiet --locked -j2 -p yu-core --features syntax --example inference_work)
probe="$CARGO_TARGET_DIR/debug/examples/inference_work"
nice -n 10 "$probe" "${files[@]}" > "$tmp/fixed-$side.csv"
cp "$tmp/extra/back_001.yu" "$tmp/warm.yu"
nice -n 10 "$probe" "$tmp/warm.yu" "$tmp"/extra/*.yu |
    awk -F, '$1!="warm"' > "$tmp/generated-$side.csv"
