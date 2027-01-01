#!/usr/bin/env bash
# From the repository root. Use one free logical CPU for the final pair.
set -euo pipefail
out=${1:?output directory}
cpu=${2:?logical CPU}
M=notes/verification/2026-12-31-main-inference
VA=notes/verification/2027-01-01-avoid-inference
VR=notes/verification/2027-01-01-shared-providers
VT=notes/verification/2027-01-01-demanded-bodies
control=154de1f66877109d50c2cc1c5e99b7c06c19a97c
final=87431c7f9e9152487ff256aacef8db946057671b
T=$(mktemp -d /tmp/yu-demand-XXXXXXXX)
trap 'rm -r -- "$T"' EXIT
export YUAMI_CACHE=off YULANG_CACHE=off YUAMI_WIDE_PROBE=1 LC_ALL=C.UTF-8
export YUAMI_WORKLOAD="$T/inputs" RUST_MIN_STACK=33554432 CARGO_PROFILE_DEV_DEBUG=0
unset YUAMI_STANDARD_HEADERS
ulimit -s 32768
python3 -B "$M/programs.py" "$T/inputs"
python3 -B "$VA/entry/cases.py" "$T/extra"
python3 -B "$VA/methods/cases.py" "$T/methods"
python3 -B "$VR/cases.py" "$T/more"
python3 -B "$M/differential.py" "$T/diffs"
python3 -B "$M/frontiers.py" "$T/fronts"
python3 -B "$VT/chains.py" "$T/series"
python3 -B "$VT/clients.py" "$T/clients"
python3 -B "$VR/prepare.py" "$T"
python3 -B "$VT/stats.py" "$T"
files=(examples/{stats/stationarity,stats/regression,bioc/pcatools,21_streaming_fit,22_variable_fit}.yu
  examples/{0[1-9],1[0-9],20,23}_*.yu tools/script-time/{dense,mix,poly,sum}.yu)
for label in algebra branches tuples records projections calls arrows callbacks callbacks2 choices maps processors strings2; do
    files+=("$T/inputs/$label.yu")
done
[[ ${#files[@]} = 43 ]]
for side in control final; do
    tree="$T/$side-src"
    mkdir "$tree"
    git archive "${!side}" | tar -x -C "$tree"
    export CARGO_TARGET_DIR="$T/build-$side"
    (cd "$tree" && cargo build --locked -j3 --release -p yu-core --lib --features syntax)
    python3 -B "$T/compare.py" --link "$CARGO_TARGET_DIR/release" "$T/time-$side"
    timeout 240s "$T/time-$side" --report "$T"/diffs/*.yu "$T"/fronts/*.yu \
        "$T"/methods/*.yu "$T"/more/*.yu > "$T/$side.reports"
    timeout 150s "$T/time-$side" --report "$T"/clients/*.yu "$T"/series/*.yu >> "$T/$side.reports"
    timeout 120s "$T/time-$side" --check > "$T/$side.checked"
    python3 -B "$T/stats/compare.py" --link "$CARGO_TARGET_DIR/release" "$T/stats-$side"
    timeout 440s "$T/stats-$side" --check > "$T/stats-$side.checked"
    python3 -B "$VA/entry/instrument.py" "$tree"
    python3 -B "$VT/trace.py" "$tree"
    export CARGO_TARGET_DIR="$T/observe-$side"
    (cd "$tree" && cargo build --locked -j3 -p yu-core --features syntax --example inference_work)
    "$CARGO_TARGET_DIR/debug/examples/inference_work" "${files[@]}" "$T"/extra/*.yu \
        "$T"/methods/*.yu "$T"/more/*.yu > "$T/$side.csv" 2>"$T/$side.err"
    "$CARGO_TARGET_DIR/debug/examples/inference_work" "$T/methods/one001.yu" \
        "$T"/series/*.yu > "$T/series-$side.csv" 2>"$T/series-$side.err"
done
cmp "$T/control.checked" "$T/final.checked"
cmp "$T/stats-control.checked" "$T/stats-final.checked"
mkdir -p "$out"
python3 -B "$M/compare_reports.py" "$T/control.reports" "$T/final.reports" | tee "$out/reports.txt"
timeout 250s taskset -c "$cpu" "$T/time-control" --pair "$T/time-final" > "$T/paired.jsonl"
python3 -B "$VR/summarize.py" "$T" "$out"
python3 -B "$VT/summary.py" "$T" "$out"
python3 -B "$VT/others.py" "$out"
timeout 550s taskset -c "$cpu" "$T/stats-control" --pair "$T/stats-final" > "$out/stats.jsonl"
python3 -B "$VT/aggregate.py" "$out/stats.jsonl"
# The five-pair sensitivity analysis also repeats the long inputs.
timeout 380s taskset -c "$cpu" python3 -B "$VR/passes.py" "$T/paired.jsonl" \
    "$T/time-control" "$T/time-final" > "$T/time.jsonl"
python3 -B "$VR/summarize.py" "$T" "$out" time.jsonl
python3 -B "$VT/others.py" "$out" time.jsonl
