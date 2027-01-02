#!/usr/bin/env bash
# "verify" checks archived traces and model output. "run" repeats the release experiment.
set -euo pipefail
dir=$(cd "$(dirname "$0")" && pwd)
cd "$(git -C "$dir" rev-parse --show-toplevel)"
base=044d64edaf981c461c15a3e4d6f2e0c3503fac15
scratch=${TMPDIR:-/tmp}
df -h "$scratch"
P=$(mktemp -d "$scratch/yu-ready.XXXXXXXX")
trap 'rm -r -- "$P"' EXIT
trap 'exit 1' HUP INT TERM
P=$(cd "$P" && pwd)
export CARGO_TARGET_DIR="$P/build" CARGO_BUILD_JOBS=6 RUST_MIN_STACK=33554432 LC_ALL=C.UTF-8
export CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0
export YUAMI_CACHE=off YULANG_CACHE=off YUAMI_WORKLOAD="$P/inputs"
unset YUAMI_STANDARD_HEADERS YU_READY_DETAIL
ulimit -s 32768
ulimit -c 0
N=notes/verification
mkdir "$P/trace" "$P/bench" "$P/focus"
python3 -B "$dir/focus.py" "$P/focus"
python3 -B "$dir/check.py"
(cd lean && lean --trust=0 -DwarningAsError=true "$dir/Snapshot.lean")
rustfmt --edition 2024 --check "$dir/probe.rs"

if [[ ${1:-verify} == verify ]]; then
    git archive "$base" crates/yu-core/src | tar xf - -C "$P/trace"
    python3 -B "$dir/observe.py" "$P/trace"
    python3 -B "$dir/worker.py" --instrument >"$P/bench/probe.rs"
    diff -u <(cd "$P/focus" && printf '%s\n' *.yu) <(awk '$2=="check"{print $1}' "$dir/checks.txt")
    cp "$dir"/{jobs,cases}.csv "$P/"
    python3 -B "$dir/simulate.py" "$P"
    for t in counts samples summary; do cmp "$dir/$t.csv" "$P/$t.csv"; done
    exit
fi
[[ $1 == run ]] || exit 2

mkdir "$P/src"
git archive "$base" | tar xf - -C "$P/src"
git archive "$base" | tar xf - -C "$P/trace"
python3 -B "$dir/observe.py" "$P/trace"
cp "$P/src/$N/2026-12-31-propagation/compare.py" "$P/bench/"
python3 -B "$P/src/$N/2026-12-31-main-inference/programs.py" "$P/inputs"
for mode in base trace; do
    source_dir="$P/src"
    args=()
    if [[ $mode == trace ]]; then
        source_dir="$P/trace"
        args=(--instrument)
    fi
    (cd "$source_dir"
     timeout 700 cargo build --release --locked -j6 -p yu-core --lib --features syntax
     python3 -B "$dir/worker.py" "${args[@]}" >"$P/bench/probe.rs"
     python3 -B "$P/bench/compare.py" --link "$P/build/release" "$P/bench/$mode"
     if [[ $mode == trace ]]; then export YU_READY_DETAIL=1; fi
     timeout 140 "$P/bench/$mode" --check >"$P/$mode.check" 2>"$P/check.events"
     timeout 90 "$P/bench/$mode" --report "$P"/focus/*.yu >"$P/$mode.report" 2>"$P/report.events"
     cmp "$dir/checks.txt" "$P/$mode.report")
done
cmp "$P/base.check" "$P/trace.check"
sha256sum "$P/trace.check"
cpu=${CPU_MAIN:-4}
(cd "$P/trace"
 export YU_READY_DETAIL=1
 timeout 90 "$P/bench/trace" --focus "$P"/focus/*.yu >"$P/focus.out" 2>"$P/focus.events"
 taskset -c "$cpu" timeout 100 "$P/bench/trace" --sample >"$P/detail.out" 2>"$P/detail.events")
for job in trace0 base1 trace1 trace2 base2 base3 trace3; do
    mode=${job%?}
    source_dir="$P/src"
    if [[ $mode == trace ]]; then source_dir="$P/trace"; fi
    (cd "$source_dir"
     taskset -c "$cpu" timeout 60 "$P/bench/$mode" --sample >"$P/$job.out" 2>"$P/$job.events")
done
rm -r -- "$P/src" "$P/trace" "$P/build" "$P/bench"
python3 -B "$dir/extract.py" "$P"
python3 -B "$dir/simulate.py" "$P"
for t in focus counts; do cmp "$dir/$t.csv" "$P/$t.csv"; done
cat "$P"/summary.csv
