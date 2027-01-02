#!/usr/bin/env bash
set -euo pipefail
dir=$(cd "$(dirname "$0")" && pwd)
cd "$(git -C "$dir" rev-parse --show-toplevel)"
rev=f4005234fac20b1c681e73279571594862677d88
df -h "${TMPDIR:-/tmp}"
P=$(mktemp -d "${TMPDIR:-/tmp}/yu-boundary.XXXXXXXX")
P=$(cd "$P" && pwd)
trap 'rm -r -- "$P"' EXIT
trap 'exit 1' HUP INT TERM
export CARGO_TARGET_DIR="$P/build" CARGO_BUILD_JOBS=6 RUST_MIN_STACK=33554432 LC_ALL=C.UTF-8
export YUAMI_CACHE=off YULANG_CACHE=off YUAMI_WORKLOAD="$P/inputs"
unset YUAMI_STANDARD_HEADERS YU_READY_DETAIL YU_POLL YU_CUT YU_CUT_LOG YU_RETAIN YU_SIGNAL YU_BINDERS YU_ORIGIN YU_BOUNDARY YU_WITNESS
ulimit -s 32768
ulimit -c 0
N=notes/verification
T=$N/2027-01-02-inference-retain
B=$N/2027-01-02-inference-prefix
H=$N/2027-01-02-inference-binders
mkdir "$P"/{src,trace,bench}
for f in "$dir"/*.sh; do bash -n "$f"; done
(cd lean && lean --trust=0 -DwarningAsError=true "$dir/Boundary.lean") | tee "$P/audit"
test "$(grep -c 'does not depend on any axioms' "$P/audit")" = 4
rustfmt --edition 2024 --check "$dir/boundary.rs"
mode=${1:-verify}
if [[ $mode == verify ]]; then
    git archive "$rev" crates/yu-core/src | tar xf - -C "$P/trace"
elif [[ $mode == run ]]; then
    git archive "$rev" | tar xf - -C "$P/src"
    git archive "$rev" | tar xf - -C "$P/trace"
    cd "$P/src"
else
    exit 2
fi
python3 -B "$B/install.py" "$P/trace"
python3 -B "$T/profile.py" "$P/trace"
python3 -B "$T/compact.py" "$P/trace"
python3 -B "$H/install.py" "$P/trace"
python3 -B "$dir/install.py" "$P/trace"
python3 -B "$H/detail.py" "$P/trace"
if [[ $mode == verify ]]; then
    cp "$dir"/{cases,cuts,audit,visits,time,pair,strict-alloc,exact-alloc,split-alloc}.csv "$P/"
    python3 -B "$dir/observe.py" "$P"
    python3 -B "$dir/compare.py" "$P"
    for name in results summary paired allocation; do cmp "$P/$name.csv" "$dir/$name.csv"; done
    exit 0
fi
python3 -B "$N/2026-12-31-main-inference/programs.py" "$P/inputs"
cp "$N/2026-12-31-propagation/compare.py" "$P/bench/"
python3 -B "$N/2027-01-02-inference-ready/worker.py" >"$P/bench/probe.rs"
for binary in base test; do
    if [[ $binary == test ]]; then cd "$P/trace"; fi
    timeout 780 cargo build --release --locked -j6 -p yu-core --lib --features syntax
    python3 -B "$P/bench/compare.py" --link "$P/build/release" "$P/bench/$binary"
    YU_BINDERS=extend YU_CUT=delta timeout 120 "$P/bench/$binary" --check >"$P/$binary.check"
done
cmp "$P/base.check" "$P/test.check"
cd "$P/src"
bash "$dir/check.sh" "$P" base split inspect exact verify strict
python3 -B "$dir/observe.py" "$P"
bash "$N/2027-01-02-inference-signal/link.sh" "$P"
bash "$dir/measure.sh" "$P"
cat "$P"/{cases,results,allocation,summary}.csv
if [[ -n ${OUTPUT_DIR:-} ]]; then
    mkdir "$OUTPUT_DIR"
    cp "$P"/*.csv "$P/checks.txt" "$OUTPUT_DIR/"
fi
