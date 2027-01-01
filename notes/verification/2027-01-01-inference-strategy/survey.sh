#!/usr/bin/env bash
# From the repository root. Emits only the CSV on stdout. No elapsed-time claims.
set -euo pipefail
scripts=$(cd "$(dirname "$0")" && pwd)
base=e5ad35f2df71b94c9604437ce6fc08b3c32be10b
work=$(mktemp -d /tmp/yu-survey-XXXXXXXX)
trap 'rm -r -- "$work"' EXIT
mkdir "$work/source"
git archive "$base" | tar -x -C "$work/source"
python3 -B "$scripts/survey_trace.py" "$work/source"
cd "$work/source"
python3 -B notes/verification/2026-12-31-main-inference/programs.py "$work/inputs"

export YUAMI_CACHE=off YULANG_CACHE=off RUST_MIN_STACK=33554432 LC_ALL=C.UTF-8
ulimit -s 32768
export CARGO_TARGET_DIR="$work/target"
CARGO_PROFILE_DEV_DEBUG=0 cargo build --locked -j3 -p yu-core --features syntax --example observe_solver >&2
files=(examples/{stats/stationarity,stats/regression,bioc/pcatools,21_streaming_fit,22_variable_fit}.yu
  examples/{0[1-9],1[0-9],20,23}_*.yu tools/script-time/{dense,mix,poly,sum}.yu)
for label in algebra branches tuples records projections calls arrows callbacks callbacks2 choices maps processors strings2; do
    files+=("$work/inputs/$label.yu")
done
"$CARGO_TARGET_DIR/debug/examples/observe_solver" "${files[@]}" >"$work/check" 2>"$work/survey" || {
    tail -n 20 "$work/survey" >&2
    exit 1
}
python3 -B "$scripts/survey_read.py" "$work/survey" --reference "$@"
