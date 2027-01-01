#!/usr/bin/env bash
# From the repository root on Linux x86_64 with glibc. Evidence goes to stdout.
set -euo pipefail
X=notes/verification/2027-01-01-inference-operands
W=notes/verification/2027-01-01-inference-sites
V=notes/verification/2027-01-01-inference-cursors
D=notes/verification/2027-01-01-inference-cold
R=notes/verification/2027-01-01-inference-reuse
M=notes/verification/2026-12-31-main-inference
base=f66e8337b1c70e481597a7f162920d154a6d04a2
trial=6d24a0295e211f2c1ca8178e851bf76f906e3590
final=99bf51d41b07d6499254e215e9dadbe80dd5e11e
cpu=${CPU:-10}
P=$(mktemp -d "${TMPDIR:-/tmp}/yu-inference-operands.XXXXXXXX")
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
python3 -B "$X/cases.py" "$P/operands"

for side in control trial final; do
    rev=$base
    if [[ $side == trial ]]; then rev=$trial; fi
    if [[ $side == final ]]; then
        rev=$final
        python3 -B "$D/five.py" "$P"
    fi
    mkdir "$P/src"
    bash "$R/archive.sh" "$rev" | tar -xf - -C "$P/src"
    (cd "$P/src" && CARGO_TARGET_DIR="$P/build" cargo build -j7 --locked --release -p yu-core --lib --features syntax)
    for dir in bench trace reports; do
        python3 -B "$P/$dir/compare.py" --link "$P/build/release" "$P/$dir/$side"
    done
    rm -r -- "$P/src" "$P/build"
    echo "$side"
    time timeout 65s taskset -c "$cpu" "$P/trace/$side" "${files[@]}" "$P/inputs/weak.yu" > "$P/$side.csv" 2>"$P/$side.bin"
    cat "$P/$side.csv"
    python3 -B "$D/stacks.py" "$P/trace/$side" "$P/$side.bin"
    timeout 90s "$P/reports/$side" --report "$P"/operands/*.yu > "$P/$side.operands"
    cmp "$P/control.operands" "$P/$side.operands"
    if [[ $side == trial ]]; then
        time timeout 200s taskset -c "$cpu" "$P/bench/control" --pair "$P/bench/trial" > "$P/trial.jsonl"
    else
        if [[ $side == final ]]; then
            time timeout 200s taskset -c "$cpu" "$P/bench/final" --pair "$P/bench/control" > "$P/final.jsonl"
        fi
        timeout 60s "$P/reports/$side" --report "$P"/sites/*.yu > "$P/$side.sites"
        cmp "$P/control.sites" "$P/$side.sites"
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
python3 -B "$M/compare_reports.py" "$P/control.operands" "$P/final.operands"
