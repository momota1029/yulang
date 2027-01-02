#!/usr/bin/env bash
set -euo pipefail
dir=$(cd "$(dirname "$0")" && pwd)
cd "$(git -C "$dir" rev-parse --show-toplevel)"
rev=8e0d6a180191984eded8f0613ee77164d959e196
df -h "${TMPDIR:-/tmp}"
P=$(mktemp -d "${TMPDIR:-/tmp}/yu-prefix.XXXXXXXX")
trap 'rm -r -- "$P"' EXIT
trap 'exit 1' HUP INT TERM
P=$(cd "$P" && pwd)
export CARGO_TARGET_DIR="$P/build" CARGO_BUILD_JOBS=6 RUST_MIN_STACK=33554432 LC_ALL=C.UTF-8
export CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0 YUAMI_CACHE=off YULANG_CACHE=off YUAMI_WORKLOAD="$P/inputs"
unset YUAMI_STANDARD_HEADERS YU_READY_DETAIL YU_POLL YU_CUT YU_CUT_LOG
ulimit -s 32768
ulimit -c 0
N=notes/verification
B=$N/2027-01-02-inference-cuts
mkdir "$P"/{src,trace,bench}
for f in "$dir"/*.sh; do bash -n "$f"; done
(cd lean && lean --trust=0 -DwarningAsError=true "$dir/Prefix.lean")
rustfmt --edition 2024 --check "$dir"/{tests,local}.rs
rustc --edition 2024 --test -Dwarnings "$dir/tests.rs" -o "$P/tests"
"$P/tests"
mode=${1:-verify}
if [[ $mode == verify ]]; then
    git archive "$rev" crates/yu-core/src | tar xf - -C "$P/trace"
    python3 -B "$dir/install.py" "$P/trace"
    cp "$dir"/{cases,cuts,time,base-alloc,guard-alloc,delta-alloc,local}.csv "$P/"
    python3 -B "$dir/events.py" "$P"
    python3 -B "$dir/compare.py" verify "$P"
    python3 -B "$dir/local.py" "$P"
    for name in summary allocation local-summary; do cmp "$P/$name.csv" "$dir/$name.csv"; done
    exit 0
fi
[[ $mode == run ]] || exit 2
git archive "$rev" | tar xf - -C "$P/src"
git archive "$rev" | tar xf - -C "$P/trace"
python3 -B "$dir/install.py" "$P/trace"
cd "$P/src"
python3 -B "$N/2026-12-31-main-inference/programs.py" "$P/inputs"
cp "$N/2026-12-31-propagation/compare.py" "$P/bench/"
python3 -B "$N/2027-01-02-inference-ready/worker.py" >"$P/bench/probe.rs"
for binary in base test; do
    if [[ $binary == test ]]; then cd "$P/trace"; fi
    timeout 780 cargo build --release --locked -j6 -p yu-core --lib --features syntax
    python3 -B "$P/bench/compare.py" --link "$P/build/release" "$P/bench/$binary"
    timeout 110 "$P/bench/$binary" --check >"$P/$binary.check"
done
cmp "$P/base.check" "$P/test.check"
cd "$P/src"
bash "$dir/check.sh" "$P"
python3 -B "$dir/events.py" "$P"
cat "$P/cases.csv"
python3 -B "$dir/link-local.py" "$P"
taskset -c "${CPU_MAIN:-4}" timeout 60 "$P/local" "$B/cuts.csv" >"$P/local.csv"
python3 -B "$dir/local.py" "$P"
bash "$dir/measure.sh" "$P"
cat "$P/local-summary.csv" "$P/summary.csv" "$P/allocation.csv"
