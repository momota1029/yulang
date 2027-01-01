#!/usr/bin/env bash
# From a repository containing the pinned commit, with a new destination.
set -euo pipefail
scripts=$(cd "$(dirname "$0")"; pwd)
rev=e5ae8a40dc53dc2f31499eee5054c62e7bb681b7
mkdir "${1:?specify a new output directory outside your worktree}"
out=$(cd "$1"; pwd)
tmp=$(mktemp -d "$out/build-XXXXXXXX")
trap 'rm -r -- "$tmp"' EXIT
mkdir "$tmp/source"
git archive "$rev" | tar xf - -C "$tmp/source"
python3 -B "$scripts/instrument.py" "$tmp/source"
export CARGO_TARGET_DIR="$tmp/target" CARGO_PROFILE_DEV_DEBUG=0 CARGO_BUILD_JOBS=2
export YUAMI_CACHE=off YULANG_CACHE=off RUST_MIN_STACK=33554432 LC_ALL=C.UTF-8
ulimit -s 32768
(
    cd "$tmp/source"
    python3 -B notes/verification/2026-12-31-main-inference/programs.py "$tmp/inputs"
    cargo build --locked -j2 -p yu-core --features syntax --example cone >"$out/build.log" 2>&1
    files=(examples/{stats/stationarity,stats/regression,bioc/pcatools,21_streaming_fit,22_variable_fit}.yu
      examples/{0[1-9],1[0-9],20,23}_*.yu tools/script-time/{dense,mix,poly,sum}.yu)
    for label in algebra branches tuples records projections calls arrows callbacks callbacks2 choices maps processors strings2; do
        files+=("$tmp/inputs/$label.yu")
    done
    [[ ${#files[@]} -eq 43 ]]
    timeout 300 "$CARGO_TARGET_DIR/debug/examples/cone" "${files[@]}" > "$out/cone.csv" 2> "$out/check.log"
)
grep -x 'dense checks=105625 rejected=[0-9]* isolated_conflict=1' "$out/check.log"
python3 -B "$scripts/check.py" "$out/cone.csv" > "$out/totals.csv"
