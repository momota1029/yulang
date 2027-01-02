#!/usr/bin/env bash
# Run from a non-shallow checkout. Only the pinned archives are modified.
set -euo pipefail
dir=$(cd "$(dirname "$0")" && pwd)
cd "$(git -C "$dir" rev-parse --show-toplevel)"
rev=f31d41dd99105eed1012c94ff484548ee782bcde
df -h "${TMPDIR:-/tmp}"
P=$(mktemp -d "${TMPDIR:-/tmp}/yu-cuts.XXXXXXXX")
trap 'rm -r -- "$P"' EXIT
trap 'exit 1' HUP INT TERM
P=$(cd "$P" && pwd)
export CARGO_TARGET_DIR="$P/build" CARGO_BUILD_JOBS=6 RUST_MIN_STACK=33554432 LC_ALL=C.UTF-8
export CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0
export YUAMI_CACHE=off YULANG_CACHE=off YUAMI_WORKLOAD="$P/inputs"
unset YUAMI_STANDARD_HEADERS YU_READY_DETAIL YU_CUT YU_CUT_LOG
ulimit -s 32768
ulimit -c 0
N=notes/verification
mkdir "$P"/{bench,trace,initial}
(cd lean && lean --trust=0 -DwarningAsError=true "$dir/Replay.lean")
rustfmt --edition 2024 --check "$dir/study.rs"
cp "$dir"/{study.rs,observe.py} "$P/initial/"
(cd "$P/initial" && patch -s -p1 < "$dir/initial.patch")
for file in "$dir"/*.sh; do bash -n "$file"; done
mode=${1:-verify}
if [[ $mode == verify ]]; then
    for src in "$dir" "$P/initial"; do
        git archive "$rev" crates/yu-core/src | tar xf - -C "$P/trace"
        python3 -B "$src/observe.py" "$P/trace"
        if [[ $src == "$dir" ]]; then python3 -B "$dir/detail.py" "$P/trace"; fi
    done
    python3 -B "$dir/order.py" "$dir"
    cp "$dir"/{sites,cuts,cases,time,base-alloc,guard-alloc}.csv "$P/"
    python3 -B "$dir/extract.py" "$P"
    python3 -B "$dir/timing.py" "$P"
    for name in targets summary allocation; do cmp "$P/$name.csv" "$dir/$name.csv"; done
    exit 0
fi
if [[ $mode == detail ]]; then
    git archive "$rev" | tar xf - -C "$P/trace"
    python3 -B "$N/2026-12-31-main-inference/programs.py" "$P/inputs"
    bash "$dir/detail.sh" "$P"
    sha256sum "$P/detail.types"
    python3 -B "$dir/order.py" "$P"
    exit 0
fi
[[ $mode == run || $mode == initial ]] || exit 2
mkdir "$P/src"
git archive "$rev" | tar xf - -C "$P/src"
git archive "$rev" | tar xf - -C "$P/trace"
source_dir=$dir
if [[ $mode == initial ]]; then source_dir=$P/initial; fi
python3 -B "$source_dir/observe.py" "$P/trace"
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
python3 -B "$dir/extract.py" "$P"
cat "$P/cases.csv"
if [[ $mode == initial ]]; then exit 0; fi
cat "$P/targets.csv"
bash "$dir/timing.sh" "$P"
python3 -B "$dir/timing.py" "$P"
cat "$P/summary.csv" "$P/allocation.csv"
