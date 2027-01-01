#!/usr/bin/env bash
# From the repository root. Use one free logical CPU for the final pair.
set -euo pipefail
out=${1:?output directory}
cpu=${2:?logical CPU}
M=notes/verification/2026-12-31-main-inference
VA=notes/verification/2027-01-01-avoid-inference
VR=notes/verification/2027-01-01-shared-providers
control=a11b7f8f8335d14279f04d43d5410cf2803820ef
final=247aed6600e14e2070206b01f7124d386168c502
T=$(mktemp -d /tmp/yu-reuse-XXXXXXXX)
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
python3 -B "$VR/prepare.py" "$T"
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
    if [[ ${3:-} = extended ]]; then
        (cd "$tree" &&
            cargo run --locked -j3 --release -p yu-core --features syntax \
                --example standard_headers -- "$T/$side.headers" &&
            YUAMI_STANDARD_HEADERS="$T/$side.headers" cargo build --locked -j3 \
                --release -p yu-core --lib --features syntax)
        python3 -B "$T/compare.py" --link "$CARGO_TARGET_DIR/release" "$T/warm-$side"
    fi
    python3 -B "$VA/entry/instrument.py" "$tree"
    export CARGO_TARGET_DIR="$T/observe-$side"
    (cd "$tree" && cargo build --locked -j3 -p yu-core --features syntax --example inference_work)
    "$CARGO_TARGET_DIR/debug/examples/inference_work" "${files[@]}" "$T"/extra/*.yu \
        "$T"/methods/*.yu "$T"/more/*.yu > "$T/$side.csv"
done
mkdir -p "$out"
python3 -B "$M/compare_reports.py" "$T/control.reports" "$T/final.reports" | tee "$out/reports.txt"
timeout 250s taskset -c "$cpu" "$T/time-control" --pair "$T/time-final" > "$T/paired.jsonl"
python3 -B "$VR/summarize.py" "$T" "$out"
# The extended experiment uses the same two workers, followed by
# executables with their own generated standard library images.
if [[ ${3:-} = extended ]]; then
    timeout 250s taskset -c "$cpu" "$T/time-control" --pair "$T/time-final" > "$T/repeated.jsonl"
    for prog in time-control time-final warm-control warm-final; do
        timeout 100s "$T/$prog" --check > "$T/$prog.checked"
        cmp "$T/time-control.checked" "$T/$prog.checked"
    done
    for image in time warm; do
        timeout 220s taskset -c "$cpu" python3 -B "$VR/passes.py" "$T/paired.jsonl" \
            "$T/$image-control" "$T/$image-final" > "$T/$image.jsonl"
    done
    python3 -B "$VR/summarize.py" "$T" "$out" repeated.jsonl time.jsonl warm.jsonl
fi
