#!/usr/bin/env bash
# From the repository root. Use one free logical CPU for the comparisons.
set -euo pipefail
out=${1:?output directory}
cpu=${2:?logical CPU}
M=notes/verification/2026-12-31-main-inference
VA=notes/verification/2027-01-01-avoid-inference
VR=notes/verification/2027-01-01-shared-providers
VT=notes/verification/2027-01-01-demanded-bodies
VF=notes/verification/2027-01-01-first-solve
VO=notes/verification/2027-01-01-receiver-extension
old=4a66fb5869ca74cb4b091bfaf77ad777b08f1bee
new=${3:-394e9bb1e87ce292db31901b45577885d06e2d55}
T=$(mktemp -d /tmp/yu-watches-XXXXXXXX)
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
python3 -B "$VO/boundaries.py" "$T/boundaries"
python3 -B "$VO/cases.py" "$T/probes"
python3 -B "$VR/prepare.py" "$T"
files=(examples/{stats/stationarity,bioc/pcatools,stats/regression,21_streaming_fit,22_variable_fit}.yu
  examples/{0[1-9],1[0-9],20,23}_*.yu tools/script-time/{dense,mix,poly,sum}.yu)
for label in algebra branches tuples records projections calls arrows callbacks callbacks2 choices maps processors strings2; do
    files+=("$T/inputs/$label.yu")
done
[[ ${#files[@]} = 43 ]]
for side in old new; do
    tree="$T/$side-src"
    mkdir "$tree"
    git archive "${!side}" | tar -x -C "$tree"
    export CARGO_TARGET_DIR="$T/build-$side"
    (cd "$tree" && cargo build --locked -j5 --release -p yu-core --lib --features syntax)
    python3 -B "$T/compare.py" --link "$CARGO_TARGET_DIR/release" "$T/time-$side"
    timeout 240s "$T/time-$side" --report "$T"/diffs/*.yu "$T"/fronts/*.yu \
        "$T"/methods/*.yu "$T"/more/*.yu > "$T/$side.reports"
    timeout 150s "$T/time-$side" --report "$T"/clients/*.yu "$T"/series/*.yu >> "$T/$side.reports"
    timeout 120s "$T/time-$side" --check > "$T/$side.checked"
    python3 -B "$VA/entry/instrument.py" "$tree"
    export CARGO_TARGET_DIR="$T/observe-$side"
    (cd "$tree" && cargo build --locked -j3 -p yu-core --features syntax --example inference_work)
    "$CARGO_TARGET_DIR/debug/examples/inference_work" "${files[@]}" "$T"/extra/*.yu \
        "$T"/methods/*.yu "$T"/more/*.yu > "$T/$side.csv" 2>"$T/$side.err"
    timeout 60s "$T/time-$side" --report "$T"/boundaries/*.yu > "$T/$side.boundaries"
    timeout 60s "$T/time-$side" --report "$T"/probes/*.yu > "$T/$side.probes"
    "$CARGO_TARGET_DIR/debug/examples/inference_work" "$T"/inputs/strings2.yu \
        "$T"/probes/*.yu > "$T/chain-$side.csv"
done
mkdir -p "$out"
for suffix in checked reports probes boundaries; do
    cmp "$T/old.$suffix" "$T/new.$suffix"
done
python3 -B "$M/compare_reports.py" "$T/old.reports" "$T/new.reports" | tee "$out/reports.txt"
python3 -B "$M/compare_reports.py" "$T/old.boundaries" "$T/new.boundaries" | tee "$out/boundaries.txt"
python3 -B "$M/compare_reports.py" "$T/old.probes" "$T/new.probes" | tee "$out/probes.txt"
python3 -B "$VO/count.py" "$T" "$out"
timeout 300s taskset -c "$cpu" "$T/time-old" --pair "$T/time-new" > "$T/paired.jsonl"
cp "$T/paired.jsonl" "$out"
timeout 450s taskset -c "$cpu" python3 -B "$VF/cold.py" "$T/paired.jsonl" \
    "$T/time-old" "$T/time-new" > "$out/cold.jsonl"
timeout 150s taskset -c "$cpu" python3 -B "$VO/scale.py" "$T" > "$out/scale.jsonl"
python3 -B "$VF/times.py" "$out/paired.jsonl" "$out/cold.jsonl"
python3 -B "$VO/summary.py" "$out"
