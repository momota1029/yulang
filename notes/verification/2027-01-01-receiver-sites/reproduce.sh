#!/usr/bin/env bash
# Run from the repository root. The destination receives counts.csv.
set -euo pipefail
out=${1:?output directory}
M=notes/verification/2026-12-31-main-inference
VA=notes/verification/2027-01-01-avoid-inference
VL=notes/verification/2027-01-01-branch-state
VQ=notes/verification/2027-01-01-receiver-sites
T=$(mktemp -d /tmp/yu-receive-XXXXXXXX)
trap 'rm -r -- "$T"' EXIT
export CARGO_TARGET_DIR="$T/target" CARGO_PROFILE_DEV_DEBUG=0
export YUAMI_CACHE=off YULANG_CACHE=off YUAMI_WIDE_PROBE=1 RUST_MIN_STACK=33554432
export YUAMI_WORKLOAD="$T/inputs" LC_ALL=C.UTF-8
unset YUAMI_STANDARD_HEADERS
ulimit -s 32768
mkdir "$T/tree"
git archive 1909fc5754d3b408dcad8ffffa9f8702e1c2aa42 | tar -x -C "$T/tree"
python3 -B "$M/programs.py" "$T/inputs"
python3 -B "$VA/methods/cases.py" "$T/methods"
python3 -B "$VA/entry/instrument.py" "$T/tree"
python3 -B "$VQ/observe.py" "$T/tree"
files=(examples/{stats/stationarity,bioc/pcatools,stats/regression,21_streaming_fit,22_variable_fit}.yu
  examples/{0[1-9],1[0-9],20,23}_*.yu tools/script-time/{dense,mix,poly,sum}.yu)
for label in algebra branches tuples records projections calls arrows callbacks callbacks2 choices maps processors strings2; do
    files+=("$T/inputs/$label.yu")
done
[[ ${#files[@]} = 43 ]]
build_observer() {
    (cd "$T/tree" && cargo build --locked -j3 -p yu-core --features syntax --example inference_work)
}
runner="$T/target/debug/examples/inference_work"
build_observer
"$runner" "${files[@]}" > "$T/stages.csv" 2> "$T/events"
python3 -B "$VQ/watch.py" "$T/tree"
build_observer
mkdir "$T/with"
time "$runner" "$T"/methods/one001.yu "$T"/methods/{owners,list}*.yu > "$T/with/stages-warm.csv" 2> "$T/with/events-warm"
grep -v '^one001,' "$T/with/stages-warm.csv" > "$T/with/stages-extra.csv"
sed -n '/^CASE owners001$/,$p' "$T/with/events-warm" > "$T/with/events-extra"
"$runner" "${files[@]}" > "$T/with/stages.csv" 2> "$T/with/events"
cmp "$T/stages.csv" "$T/with/stages.csv"
python3 -B "$VQ/aggregate.py" "$VL" "$T/with" "$out"
cmp "$VQ/counts.csv" "$out/counts.csv"
