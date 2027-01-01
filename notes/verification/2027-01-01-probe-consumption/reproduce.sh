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
VP=notes/verification/2027-01-01-probe-consumption
old=7f16e7d7cb4b4ce0ff780c5660f9b06e2502342f
fields=c263067a35a467f97ea50c43520a894260905236
replay=2e5364b11623bda915e331651e74ecab4697202d
new=${3:-7d340a60fa3c69ee3d20272954f84b1e06a64023}
T=$(mktemp -d /tmp/yu-consume-XXXXXXXX)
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
python3 -B "$VP/cases.py" "$T/added"
python3 -B "$VP/trials.py" "$T/trials"
echo 'say: ({index:(\j -> j+2),})[0]' > "$T/index.yu"
echo 'say: ({index:(\j -> j+2),}).index 0' > "$T/method.yu"
python3 -B "$VR/prepare.py" "$T"
files=(examples/{stats/stationarity,bioc/pcatools,stats/regression,21_streaming_fit,22_variable_fit}.yu
  examples/{0[1-9],1[0-9],20,23}_*.yu tools/script-time/{dense,mix,poly,sum}.yu)
for label in algebra branches tuples records projections calls arrows callbacks callbacks2 choices maps processors strings2; do
    files+=("$T/inputs/$label.yu")
done
[[ ${#files[@]} = 43 ]]
for side in old fields replay new; do
    tree="$T/$side-src"
    mkdir "$tree"
    git archive "${!side}" | tar -x -C "$tree"
    if [[ $side != fields ]]; then
        export CARGO_TARGET_DIR="$T/build-$side"
        (cd "$tree" && cargo build --locked -j3 --release -p yu-core --lib --features syntax)
        python3 -B "$T/compare.py" --link "$CARGO_TARGET_DIR/release" "$T/time-$side"
        timeout 300s "$T/time-$side" --report "$T"/{diffs,fronts,methods,more}/*.yu > "$T/$side.reports"
        timeout 190s "$T/time-$side" --report "$T"/{clients,series,probes,boundaries}/*.yu >> "$T/$side.reports"
        timeout 120s "$T/time-$side" --report "$T"/added/*.yu > "$T/$side.added"
        timeout 120s "$T/time-$side" --report "$T"/trials/*.yu > "$T/$side.trials"
        "$T/time-$side" --report "$T/index.yu" "$T/method.yu" > "$T/$side.short"
        timeout 120s "$T/time-$side" --check > "$T/$side.checked"
    fi
    python3 -B "$VA/entry/instrument.py" "$tree"
    if [[ $side == old ]]; then
        python3 -B "$VP/origins.py" "$tree"
    fi
    export CARGO_TARGET_DIR="$T/observe-$side"
    (cd "$tree" && cargo build --locked -j2 -p yu-core --features syntax --example inference_work)
    "$CARGO_TARGET_DIR/debug/examples/inference_work" "${files[@]}" "$T"/{extra,methods,more}/*.yu > "$T/$side.csv" 2>"$T/$side.err"
    if [[ $side != fields ]]; then
        "$CARGO_TARGET_DIR/debug/examples/inference_work" "$T"/trials/*.yu > "$T/trials-$side.csv" 2>"$T/trials-$side.err"
    fi
done
mkdir -p "$out"
for suffix in checked reports added trials short; do
    cmp "$T/old.$suffix" "$T/replay.$suffix"
    cmp "$T/old.$suffix" "$T/new.$suffix"
done
for suffix in reports added trials; do
    python3 -B "$M/compare_reports.py" "$T/old.$suffix" "$T/new.$suffix" | tee "$out/$suffix.txt"
done
cp "$T/new.short" "$out/short.txt"
python3 -B "$VP/locations.py" "$T/old.err" > "$out/locations.csv"
python3 -B "$VP/count.py" "$T" "$out"
python3 -B "$VP/summary.py" "$out"
timeout 300s taskset -c "$cpu" "$T/time-old" --pair "$T/time-new" > "$T/paired.jsonl"
cp "$T/paired.jsonl" "$out"
timeout 450s taskset -c "$cpu" python3 -B "$VF/cold.py" "$T/paired.jsonl" \
    "$T/time-old" "$T/time-new" > "$out/cold.jsonl"
python3 -B "$VF/times.py" "$out/paired.jsonl" "$out/cold.jsonl"
timeout 150s taskset -c "$cpu" python3 -B "$VP/time_trials.py" "$T" \
    "$T/time-old" "$T/time-replay" "$T/time-new" > "$out/trials.jsonl"
python3 -B "$VP/time_trials.py" "$out/trials.jsonl"
