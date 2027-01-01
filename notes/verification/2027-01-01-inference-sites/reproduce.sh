#!/usr/bin/env bash
# From the repository root on Linux x86_64 with glibc. Evidence goes to stdout.
set -euo pipefail
W=notes/verification/2027-01-01-inference-sites
V=notes/verification/2027-01-01-inference-cursors
D=notes/verification/2027-01-01-inference-cold
R=notes/verification/2027-01-01-inference-reuse
M=notes/verification/2026-12-31-main-inference
base=560e89fc40dd9cebb930a707250a26ab912ae101
trial=ce3b99a21edcc668976880810f98a63df57c6fb2
final=bf5dc51a8f36e1c3458409b5ca7841ee5fab7ee4
cpu=${CPU:-10}
P=$(mktemp -d "${TMPDIR:-/tmp}/yu-inference-sites.XXXXXXXX")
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
python3 -B "$V/cases.py" "$P/cursors"
python3 -B "$W/cases.py" "$P/sites"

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
    timeout 60s "$P/reports/$side" --report "$P"/sites/*.yu > "$P/$side.sites"
    cmp "$P/control.sites" "$P/$side.sites"
    if [[ $side == trial ]]; then
        time timeout 200s taskset -c "$cpu" "$P/bench/control" --pair "$P/bench/trial" > "$P/trial.jsonl"
    else
        if [[ $side == final ]]; then
            time timeout 200s taskset -c "$cpu" "$P/bench/final" --pair "$P/bench/control" > "$P/final.jsonl"
        fi
        timeout 60s "$P/reports/$side" --report "$P"/cursors/*.yu > "$P/$side.cursors"
        timeout 75s "$P/bench/$side" --public > "$P/$side.public"
        timeout 250s bash "$R/check.sh" "$P/reports" "$side"
    fi
    if [[ $side != control ]]; then
        cat "$P/$side.jsonl"
        python3 -B "$R/summary.py" "$P/$side.jsonl"
    fi
done
cmp "$P/control.public" "$P/final.public"
bash "$R/verify.sh" "$P/reports"
cmp "$P/control.cursors" "$P/final.cursors"
python3 -B "$M/compare_reports.py" "$P/control.cursors" "$P/final.cursors"
python3 -B "$M/compare_reports.py" "$P/control.sites" "$P/final.sites"
