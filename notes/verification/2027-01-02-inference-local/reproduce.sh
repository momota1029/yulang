#!/usr/bin/env bash
# Run from a checkout with the measured history. Use --time for release timings.
set -euo pipefail
repo=$(git rev-parse --show-toplevel)
here=$(cd "$(dirname "$0")" && pwd)
base=73b18eea7ccdd222b008e4a15ec685ddf4eb66f7
df -h "${TMPDIR:-/tmp}"
P=$(mktemp -d -t yu-local-XXXXXXXX)
trap 'rm -r -- "$P"' EXIT
export CARGO_TARGET_DIR="$P/build" CARGO_BUILD_JOBS=7 CARGO_PROFILE_DEV_DEBUG=0
export YUAMI_CACHE=off YULANG_CACHE=off YUAMI_WORKLOAD="$P/inputs"
export RUST_MIN_STACK=33554432 LC_ALL=C.UTF-8
unset YUAMI_STANDARD_HEADERS
ulimit -s 32768
mkdir "$P/src" "$P/probe" "$P/bench"
git -C "$repo" archive "$base" | tar -xf - -C "$P/src"
cd "$P/src"
N=notes/verification
M=$N/2026-12-31-main-inference
U=$N/2027-01-02-inference-upper
R=crates/yu-core/src/effect/nominal/syntax/script/rows
python3 -B "$M/programs.py" "$P/inputs"
cp "$N/2026-12-31-propagation/compare.py" "$M/probe.rs" "$P/bench/"
cp "$P/bench/compare.py" "$P/probe/"
sed -e '/let checked = lib$/i\                eprintln!("CASE {}", file.file_stem().unwrap().to_str().unwrap());' \
    -e '/println!("{file:?} {checked:?}");/a\                eprintln!("DONE");' \
    "$M/probe.rs" >"$P/probe/probe.rs"

restore_variant() {
    git -C "$repo" archive "$base" -- "$R.rs" "$R" | tar -xf -
    if [[ $1 != before ]]; then
        git -C "$repo" cat-file blob f5e97b18b26fb5fb7a8ec4f403ab3af7764894bf >"$R/graph/exposure.rs"
    fi
    if [[ $1 == full ]]; then
        git apply --unidiff-zero "$here/lexical.patch"
    fi
}

for side in original before full; do
    if [[ $side != original ]]; then
        restore_variant "$side"
        python3 -B "$here/instrument.py" "$P/src"
        python3 -B "$here/stack.py" "$P/src"
    fi
    timeout 480 cargo build --locked -p yu-core --features syntax --lib
    python3 -B "$P/probe/compare.py" --link "$P/build/debug" "$P/probe/$side"
    time timeout 150 "$P/probe/$side" --check >"$P/$side.check" 2>"$P/$side.events"
    cmp "$P/original.check" "$P/$side.check"
    if [[ $side != original ]]; then
        python3 -B "$here/read.py" "$P/$side.events" "$P/$side"
        head -2 "$P/$side/activity.csv"
        head -2 "$P/$side/walks.csv"
    fi
done
for report in activity inputs expressions modes solves walks; do
    cmp "$P/before/$report.csv" "$here/$report.csv"
    case "$report" in
        activity|inputs|walks) cmp "$P/full/$report.csv" "$here/full/$report.csv" ;;
        *) cmp "$P/full/$report.csv" "$P/before/$report.csv" ;;
    esac
done
rm -r -- "$P/build/debug" "$P/probe"
[[ ${1:-} == --time ]] || exit 0

B=$N/2027-01-02-inference-cooccurrence
python3 -B "$M/differential.py" "$P/diffs"
python3 -B "$M/frontiers.py" "$P/fronts"
for side in before walk full; do
    restore_variant "$side"
    timeout 570 cargo build --locked --release -p yu-core --features syntax --lib
    python3 -B "$P/bench/compare.py" --link "$P/build/release" "$P/bench/$side"
    timeout 120 "$P/bench/$side" --report "$P"/{inputs,diffs,fronts}/*.yu \
        "$B"/{together,apart,identity,choose}.yu "$N/2027-01-02-inference-joins/wide.yu" \
        "$here"/cases/*.yu >"$P/$side.reports"
    cmp "$P/before.reports" "$P/$side.reports"
done
python3 -B "$M/compare_reports.py" "$P/before.reports" "$P/full.reports"
rm -r -- "$P/build"
for file in time summary; do
    sed 's/"before", "seed", "equal"/"before", "walk", "full"/' "$U/$file.py" >"$P/$file.py"
done
time timeout 210 taskset -c "${CPU:-10}" python3 -B "$P/time.py" "$P" | tee "$P/timings.csv"
python3 -B "$P/summary.py" "$P/timings.csv"
