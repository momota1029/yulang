#!/usr/bin/env bash
# verify uses the stored data. run also builds and executes the two archives.
set -euo pipefail
dir=$(cd "$(dirname "$0")" && pwd)
cd "$(git -C "$dir" rev-parse --show-toplevel)"
base=eabeeac454ffed089ed4cbd6fe572ced54c35339
scratch=${TMPDIR:-/tmp}
df -h "$scratch"
P=$(mktemp -d "$scratch/yu-move.XXXXXXXX")
trap 'rm -r -- "$P"' EXIT
trap 'exit 1' HUP INT TERM
P=$(cd "$P" && pwd)
export CARGO_TARGET_DIR="$P/build" CARGO_BUILD_JOBS=6 RUST_MIN_STACK=33554432 LC_ALL=C.UTF-8
export CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0
export YUAMI_CACHE=off YULANG_CACHE=off YUAMI_WORKLOAD="$P/inputs"
unset YUAMI_STANDARD_HEADERS YU_READY_DETAIL YU_POLL
ulimit -s 32768
ulimit -c 0
N=notes/verification
B=$N/2027-01-02-inference-ready
mkdir "$P/trace" "$P/bench" "$P/focus" "$P/extra"
(cd lean && lean --trust=0 -DwarningAsError=true "$dir/Publish.lean")
rustfmt --edition 2024 --check "$dir/experiment.rs" "$dir/bench.rs"
python3 -B "$N/2026-12-31-main-inference/programs.py" "$P/inputs"
python3 -B "$dir/inputs.py" "$P/inputs" "$P/focus" "$P/extra"
if [[ ${1:-verify} == verify ]]; then
    git archive "$base" crates/yu-core/src | tar xf - -C "$P/trace"
    python3 -B "$dir/observe.py" "$P/trace"
    cp "$dir/causes.csv" "$dir/positions.csv" "$P/"
    python3 -B "$dir/classify.py" "$P"
    python3 -B "$dir/opportunity.py" "$P"
    for name in causes-summary alignment opportunity; do
        cmp "$dir/$name.csv" "$P/$name.csv"
    done
    for mode in block poll mid-block mid-poll; do
        cp "$dir/$mode.csv" "$P/"
        python3 -B "$dir/summarize.py" "$P/$mode.csv"
        cmp "$dir/$mode-summary.csv" "$P/$mode-summary.csv"
        grep '^checked ' "$dir/$mode.txt" >"$P/$mode.checked"
    done
    cmp "$P/block.checked" "$P/poll.checked"
    head -n8 "$dir/checks.txt" | cmp - "$P/block.checked"
    cmp "$P/mid-block.checked" "$P/mid-poll.checked"
    test "$(wc -l < "$P/mid-block.checked")" -eq 20
    exit
fi
[[ $1 == run ]] || exit 2
mkdir "$P/src"
git archive "$base" | tar xf - -C "$P/src"
git archive "$base" | tar xf - -C "$P/trace"
python3 -B "$dir/observe.py" "$P/trace"
cp "$P/src/$N/2026-12-31-propagation/compare.py" "$P/bench/"
for mode in base trace; do
    source_dir="$P/src"
    args=()
    if [[ $mode == trace ]]; then
        source_dir="$P/trace"
        args=(--instrument)
    fi
    (cd "$source_dir"
     timeout 760 cargo build --release --locked -j6 -p yu-core --lib --features syntax
     python3 -B "$B/worker.py" "${args[@]}" >"$P/bench/probe.rs"
     python3 -B "$P/bench/compare.py" --link "$P/build/release" "$P/bench/$mode"
     if [[ $mode == trace ]]; then export YU_READY_DETAIL=1; fi
     timeout 140 "$P/bench/$mode" --check >"$P/$mode.check" 2>"$P/check.events"
     timeout 90 "$P/bench/$mode" --report "$P"/focus/*.yu >"$P/$mode.report" 2>"$P/report.events")
done
for name in check report; do cmp "$P/base.$name" "$P/trace.$name"; done
sha256sum "$P/base."{check,report}
cpu=${CPU_MAIN:-4}
helper=${CPU_HELPER:-10}
(cd "$P/trace"
 YU_READY_DETAIL=1 taskset -c "$cpu" timeout 90 "$P/bench/trace" --sample >"$P/cases" 2>"$P/events"
 cp "$dir/bench.rs" "$P/bench/probe.rs"
 python3 -B "$P/bench/compare.py" --link "$P/build/release" "$P/bench/test")
python3 -B "$dir/classify.py" "$P"
cmp "$dir/causes.csv" "$P/causes.csv"
cmp "$dir/positions.csv" "$P/positions.csv"
python3 -B "$dir/opportunity.py" "$P"
cat "$P/causes-summary.csv" "$P/alignment.csv" "$P/opportunity.csv"
timeout 60 "$P/bench/test" verify "$cpu" "$helper" "$P"/focus/*.yu "$P"/extra/{bound,float,floats}.yu 2>"$P/check.log"
grep '^checked ' "$P/check.log" >"$P/checks.txt"
cmp "$dir/checks.txt" "$P/checks.txt"
if timeout 60 "$P/bench/test" verify "$cpu" "$helper" "$P/extra/external.yu" 2>"$P/rejected.log"; then
    exit 1
fi
grep -F 'external references at 0' "$P/rejected.log"
for mode in block poll; do
    if [[ $mode == poll ]]; then export YU_POLL=1; fi
    timeout 60 "$P/bench/test" time "$cpu" "$helper" "$P"/focus/*.yu >"$P/$mode.csv"
    python3 -B "$dir/summarize.py" "$P/$mode.csv"
    cat "$P/$mode-summary.csv"
done
for mode in peak1 peak2; do
    /usr/bin/time -f "$mode %M KiB %e s" timeout 60 "$P/bench/test" "$mode" "$cpu" "$helper" "$P"/focus/*.yu
done
unset YU_POLL
for mode in mid-block mid-poll; do
    if [[ $mode == mid-poll ]]; then export YU_POLL=1; fi
    timeout 60 "$P/bench/test" mid "$cpu" "$helper" "$P"/focus/*.yu >"$P/$mode.csv"
    python3 -B "$dir/summarize.py" "$P/$mode.csv"
    cat "$P/$mode-summary.csv"
done
