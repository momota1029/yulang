#!/usr/bin/env bash
# verify (default) checks the archived evidence. run also rebuilds the workers.
set -euo pipefail
dir=$(cd "$(dirname "$0")" && pwd)
cd "$(git -C "$dir" rev-parse --show-toplevel)"
base=ae411a98d687045175a553acdfb1889a741ff953
scratch=${TMPDIR:-/tmp}
df -h "$scratch"
P=$(mktemp -d "$scratch/yu-arrival.XXXXXXXX")
trap 'rm -r -- "$P"' EXIT
trap 'exit 1' HUP INT TERM
P=$(cd "$P" && pwd)
export CARGO_TARGET_DIR="$P/build" CARGO_BUILD_JOBS=6 RUST_MIN_STACK=33554432 LC_ALL=C.UTF-8
export CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0
export YUAMI_CACHE=off YULANG_CACHE=off YUAMI_WORKLOAD="$P/inputs"
unset YUAMI_STANDARD_HEADERS
ulimit -s 32768
ulimit -c 0
N=notes/verification
mkdir "$P/trace" "$P/bench" "$P/focus"
python3 -B "$dir/focus.py" "$P/focus"
python3 -B "$dir/resume.py"
python3 -B "$dir/propagate.py"
(cd lean
 for f in Arrival Resume; do lean --trust=0 -DwarningAsError=true "$dir/$f.lean"; done)
rustfmt --edition 2024 --check "$dir/arrival.rs" "$dir/kernel.rs" "$dir/handoff.rs"
for bin in kernel handoff; do
    rustc --edition 2024 -Dwarnings -O "$dir/$bin.rs" -o "$P/$bin"
done

if [[ ${1:-verify} == verify ]]; then
    git archive "$base" crates/yu-core/src | tar xf - -C "$P/trace"
    python3 -B "$dir/observe.py" "$P/trace"
    python3 -B "$dir/worker.py" >"$P/bench/probe.rs"
    diff -u <(cd "$P/focus" && printf '%s\n' *.yu) <(awk '$2=="check"{print $1}' "$dir/checks.txt")
    cp "$dir"/{counts,prefix,alarms,handoff,kernel,repeat,second}.csv "$P/"
    python3 -B "$dir/summarize.py" "$P"
    for table in counts prefix alarms handoff kernel repeat second; do
        cmp "$P/$table-summary.csv" "$dir/$table-summary.csv"
    done
    exit
fi
[[ $1 == run ]] || exit 2

mkdir "$P/src"
git archive "$base" | tar xf - -C "$P/src"
cp "$P/src/$N/2026-12-31-propagation/compare.py" "$P/bench/"
python3 -B "$P/src/$N/2026-12-31-main-inference/programs.py" "$P/inputs"
for mode in base trace; do
    source_dir="$P/src"
    if [[ $mode == trace ]]; then
        source_dir="$P/trace"
        git archive "$base" | tar xf - -C "$source_dir"
        python3 -B "$dir/observe.py" "$source_dir"
    fi
    (cd "$source_dir"
     timeout 650 cargo build --release --locked -j6 -p yu-core --lib --features syntax
     python3 -B "$dir/worker.py" >"$P/bench/probe.rs"
     python3 -B "$P/bench/compare.py" --link "$P/build/release" "$P/bench/$mode"
     timeout 240 "$P/bench/$mode" --check >"$P/$mode.check" 2>/dev/null
     timeout 90 "$P/bench/$mode" --report "$P"/focus/*.yu >"$P/$mode.report" 2>/dev/null
     cmp "$dir/checks.txt" "$P/$mode.report"
     if [[ $mode == trace ]]; then
         cmp "$P/base.check" "$P/trace.check"
         sha256sum "$P/trace.check"
         timeout 190 "$P/bench/trace" --sample >"$P/cases" 2>"$P/events"
         timeout 90 "$P/bench/trace" --focus "$P"/focus/*.yu >"$P/focus.out" 2>"$P/focus.events"
     fi)
    rm -- "$P/bench/$mode"
done
rm -r -- "$P/src" "$P/trace" "$P/build"
python3 -B "$dir/analyze.py" "$P/events" "$P"
python3 -B "$dir/alarms.py" "$P"
main=${CPU_MAIN:-2}
helper=${CPU_HELPER:-6}
unset YUAMI_BATCH_REPEAT
timeout 70 "$P/handoff" "$main" "$helper" "$P/cold" "$P/warm" >"$P/handoff.csv"
timeout 70 "$P/kernel" "$main" "$helper" "$P/cold.jobs" "$P/warm.jobs" >"$P/kernel.csv"
YUAMI_BATCH_REPEAT=1 timeout 70 "$P/kernel" "$main" "$helper" "$P/cold.jobs" "$P/warm.jobs" >"$P/repeat.csv"
YUAMI_BATCH_REPEAT=1 timeout 70 "$P/kernel" "${CPU2_MAIN:-4}" "${CPU2_HELPER:-10}" "$P/cold.jobs" "$P/warm.jobs" >"$P/second.csv"
python3 -B "$dir/summarize.py" "$P"
for table in counts prefix alarms examples; do
    cmp "$dir/$table.csv" "$P/$table.csv"
done
cat "$P"/*-summary.csv
