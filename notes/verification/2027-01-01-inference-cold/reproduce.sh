#!/usr/bin/env bash
# From the repository root on Linux x86_64 with glibc. Evidence goes to stdout.
set -euo pipefail
D=notes/verification/2027-01-01-inference-cold
R=notes/verification/2027-01-01-inference-reuse
M=notes/verification/2026-12-31-main-inference
base=a09b2688d6033f18f9616cd71045a7c80162482e
trial=ab2d09c4256358bc385ceb83d02b8754d14439c2
final=3179df1c732a65076155407a1c335e52b97f97f1
cpu=${CPU:-10}
P=$(mktemp -d "${TMPDIR:-/tmp}/yu-inference-cold.XXXXXXXX")
trap 'rm -r -- "$P"' EXIT
export YUAMI_CACHE=off YULANG_CACHE=off YUAMI_WIDE_PROBE=1
export YUAMI_WORKLOAD="$P/inputs" RUST_MIN_STACK=33554432 LC_ALL=C.UTF-8
ulimit -s 32768
python3 -B "$M/programs.py" "$P/inputs"
python3 -B "$R/prepare.py" "$P"
python3 -B "$R/allocation.py" "$P"
python3 -B "$D/sample.py" "$P"
mkdir "$P/reports"
bash "$R/generate.sh" "$P/reports"
cp "$P/bench/compare.py" "$M/probe.rs" "$P/reports/"
source "$D/paths.sh"

for side in control trial final; do
    rev=$base
    if [[ $side == trial ]]; then rev=$trial; fi
    if [[ $side == final ]]; then
        rev=$final
        python3 -B "$D/five.py" "$P"
    fi
    mkdir "$P/src"
    git archive --format=tar "$rev" | tar -xf - -C "$P/src"
    (cd "$P/src" && CARGO_TARGET_DIR="$P/build" cargo build -j7 --locked --release -p yu-core --lib --features syntax)
    for dir in bench trace reports; do
        python3 -B "$P/$dir/compare.py" --link "$P/build/release" "$P/$dir/$side"
    done
    rm -r -- "$P/src" "$P/build"
    echo "$side"
    time timeout 65s taskset -c "$cpu" "$P/trace/$side" "${files[@]}" > "$P/$side.csv" 2>"$P/$side.bin"
    cat "$P/$side.csv"
    python3 -B "$D/stacks.py" "$P/trace/$side" "$P/$side.bin"
    if [[ $side == trial ]]; then
        time timeout 150s taskset -c "$cpu" "$P/bench/control" --pair "$P/bench/trial" > "$P/trial.jsonl"
        if [[ ${PROFILE:-0} == 1 ]]; then
            printf '%s 1\n' {0..19} | timeout 45s taskset -c "$cpu" perf record -F 1801 -e task-clock:u --all-user -o "$P/trial.perf" -- "$P/reports/trial"
            perf report -i "$P/trial.perf" --stdio --percent-limit 0.50 -s symbol --no-children
        fi
    else
        if [[ $side == final ]]; then
            time timeout 150s taskset -c "$cpu" "$P/bench/final" --pair "$P/bench/control" > "$P/final.jsonl"
        fi
        timeout 45s "$P/bench/$side" --public > "$P/$side.public"
        timeout 220s bash "$R/check.sh" "$P/reports" "$side"
    fi
    if [[ $side != control ]]; then
        cat "$P/$side.jsonl"
        python3 -B "$R/summary.py" "$P/$side.jsonl"
    fi
done
cmp "$P/control.public" "$P/final.public"
bash "$R/verify.sh" "$P/reports"
