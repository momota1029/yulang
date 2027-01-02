#!/usr/bin/env bash
set -euo pipefail
dir=$(cd "$(dirname "$0")" && pwd)
cd "$(git -C "$dir" rev-parse --show-toplevel)"
df -h "${TMPDIR:-/tmp}"
P=$(mktemp -d "${TMPDIR:-/tmp}/yu-expand.XXXXXXXX")
P=$(cd "$P" && pwd)
trap 'rm -r -- "$P"' EXIT
trap 'exit 1' HUP INT TERM
export CARGO_TARGET_DIR="$P/build" CARGO_BUILD_JOBS=6 RUST_MIN_STACK=33554432 LC_ALL=C.UTF-8
export YUAMI_CACHE=off YULANG_CACHE=off YUAMI_WORKLOAD="$P/inputs"
unset YUAMI_STANDARD_HEADERS YU_READY_DETAIL YU_POLL YU_CUT YU_CUT_LOG YU_RETAIN YU_SIGNAL YU_BINDERS YU_ORIGIN YU_BOUNDARY YU_WITNESS YU_LIFETIME YU_EXPAND
ulimit -s 32768
ulimit -c 0
N=notes/verification
B=$N/2027-01-02-inference-prefix
unset YU_TRIAL YU_FLOW_LOG
cpu=${CPU_MAIN:-10}
rev=1cc21b748ef3376145811a35f70b0bd15a07802b
mode=${1:-verify}
for file in "$dir"/*.sh; do bash -n "$file"; done
rustfmt --edition 2024 --check "$dir"/*.rs
(cd lean && lean --trust=0 -DwarningAsError=true "$dir/Handler.lean")
mkdir "$P"/{src,trace,bench}
if [[ $mode == run ]]; then
    for copy in src trace; do git archive "$rev" | tar xf - -C "$P/$copy"; done
elif [[ $mode == verify ]]; then
    git archive "$rev" crates/yu-core/src lib/std/control/flow.yu | tar xf - -C "$P/trace"
else
    exit 2
fi
python3 -B "$N/2026-12-31-main-inference/programs.py" "$P/inputs"
cp "$N/2026-12-31-propagation/compare.py" "$P/bench/"
python3 -B "$N/2027-01-02-inference-ready/worker.py" | python3 -B "$B/compare.py" flatten >"$P/bench/probe.rs"
python3 -B "$N/2027-01-01-inference-reuse/allocation.py" "$P"
python3 -B "$dir/install.py" "$P/trace"

build() (
    cd "$P/$1"
    timeout 900 cargo build --release --locked -j6 -p yu-core --lib --features syntax
    python3 -B "$P/bench/compare.py" --link "$P/build/release" "$P/bench/$2"
    timeout 120 "$P/bench/$2" --check > "$P/$2.check"
    cmp "$P/base.check" "$P/$2.check"
)
if [[ $mode == run ]]; then
    build src base
    build trace sample
    (
        cd "$P/src"
        for kind in events clock; do
            YU_EXPAND=$kind taskset -c "$cpu" timeout 120 "$P/bench/sample" --sample \
                > "$P/$kind.time" 2> "$P/$kind.log"
        done
        python3 -B "$dir/visits.py" "$P"
        python3 -B "$dir/trees.py" "$P"
    )
fi
git archive "$rev" crates/yu-core/src lib/std/control/flow.yu | tar xf - -C "$P/trace"
python3 -B "$dir/trial.py" "$P/trace"
if [[ $mode == verify ]]; then
    cp "$dir"/{profile,time,off,on,flow,trees}.csv "$P/"
    python3 -B "$dir/stats.py" "$P"
    for f in summary stages parts coverage; do cmp "$dir/$f.csv" "$P/$f.csv"; done
    exit 0
fi
build trace trial
cd "$P/src"
python3 -B "$P/alloc/compare.py" --link "$P/build/release" "$P/alloc/trial"
bash "$dir/check.sh" "$P" base off audit on
YU_TRIAL=off YU_FLOW_LOG=clock taskset -c "$cpu" timeout 120 "$P/bench/trial" --sample >"$P/flow.time" 2>"$P/flow.log"
python3 -B "$dir/meter.py" "$P"
source "$N/2027-01-01-inference-cold/paths.sh"
for mode in off on; do
    YU_TRIAL=$mode taskset -c "$cpu" timeout 150 "$P/alloc/trial" "${files[@]}" "${files[@]}" >"$P/$mode.csv"
done
timeout 260 python3 -B "$dir/compare.py" "$P" "$cpu"
python3 -B "$dir/stats.py" "$P"
head -7 "$P/summary.csv"
if [[ -n ${OUTPUT_DIR:-} ]]; then
    mkdir "$OUTPUT_DIR"
    cp "$P"/*.csv "$P/checks.txt" "$OUTPUT_DIR/"
fi
