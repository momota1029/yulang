#!/usr/bin/env bash
# Run from the repository root. Optional argument: a new directory for the CSVs.
set -euo pipefail
if (( $# > 1 )); then
    echo "usage: bash reproduce.sh [output-directory]" >&2
    exit 2
fi
here=$(cd "$(dirname "$0")" && pwd)
rev=55d6e3df16ef3309641939eedcb06e2b485036b9
tmp=$(mktemp -d -t yu-port-profile-XXXXXXXX)
trap 'rm -r -- "$tmp"' EXIT
out=${1:-"$tmp/tables"}
if [[ -e "$out" ]]; then
    echo "expected a new output directory: $out" >&2
    exit 2
fi
mkdir "$tmp/source"
git archive "$rev" | tar -xf - -C "$tmp/source"
python3 -B "$here/instrument.py" "$tmp/source"
export CARGO_TARGET_DIR="$tmp/target" CARGO_PROFILE_DEV_DEBUG=0
export YUAMI_CACHE=off YULANG_CACHE=off YUAMI_WIDE_PROBE=1
export YUAMI_WORKLOAD="$tmp/inputs" RUST_MIN_STACK=33554432 LC_ALL=C.UTF-8
ulimit -s 32768
(
    cd "$tmp/source"
    python3 -B notes/verification/2026-12-31-main-inference/programs.py "$tmp/inputs"
    cargo build --locked -j3 -p yu-core --features syntax --example inference_work
    files=(examples/{stats/stationarity,stats/regression,bioc/pcatools,21_streaming_fit,22_variable_fit}.yu
      examples/{0[1-9],1[0-9],20,23}_*.yu tools/script-time/{dense,mix,poly,sum}.yu)
    for label in algebra branches tuples records projections calls arrows callbacks callbacks2 choices maps processors strings2; do
        files+=("$tmp/inputs/$label.yu")
    done
    "$CARGO_TARGET_DIR/debug/examples/inference_work" "${files[@]}" > "$tmp/check" 2> "$tmp/events" || {
        tail -n 20 "$tmp/events" >&2
        exit 1
    }
)
gzip "$tmp/events"
python3 -B "$here/read.py" "$rev" "$tmp/events.gz" "$out" --detail
for name in port row sites openings opening_sites summary; do
    cmp "$here/$name.csv" "$out/$name.csv"
done
echo "All six recorded tables agree."
