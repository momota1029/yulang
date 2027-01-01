#!/usr/bin/env bash
# Run from the repository root. Add --time for uninstrumented release workers.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
df -h "${TMPDIR:-/tmp}"
P=$(mktemp -d -t yu-upper-XXXXXXXX)
trap 'rm -r -- "$P"' EXIT
export CARGO_TARGET_DIR="$P/build" CARGO_PROFILE_DEV_DEBUG=0 CARGO_BUILD_JOBS=7
export LC_ALL=C.UTF-8 YUAMI_CACHE=off YULANG_CACHE=off RUST_MIN_STACK=33554432
unset YUAMI_STANDARD_HEADERS
ulimit -s 32768
N=notes/verification
M=$N/2026-12-31-main-inference
B=$N/2027-01-02-inference-cooccurrence
unpack() {
    mkdir "$P/source"
    bash "$here/archive.sh" "$1" | tar -C "$P/source" -mxf -
}

for side in before seed equal; do
    unpack "$side"
    (
        cd "$P/source"
        if [[ $side == before ]]; then
            python3 -B "$M/programs.py" "$P/inputs"
        fi
        source "$N/2027-01-01-inference-cold/paths.sh"
        cp "$B/main.rs" crates/yu-core/examples/upper_count.rs
        check() {
            cargo build -j6 --locked -p yu-core --features syntax --example upper_count
            time timeout 140 "$P/build/debug/examples/upper_count" "${files[@]}" \
                >"$P/$1.check" 2>"$P/$1.events" || { tail -8 "$P/$1.events" >&2; exit 1; }
        }
        if [[ $side == before ]]; then check original; fi
        python3 -B "$here/instrument.py" "$P/source"
        check "$side"
        cmp "$P/original.check" "$P/$side.check"
    )
    rm -r -- "$P/source"
    if [[ $side == equal ]]; then
        cmp "$P/seed.events" "$P/equal.events"
    else
        awk '$1=="CASE" || $1=="END" || ($1=="E" && $3==1) {print}
             $1=="P" {print $2}' "$P/$side.events" >"$P/$side.writes"
        python3 -B "$here/read.py" "$P/$side.events" "$P/$side"
        for table in passes seeds; do cmp "$P/$side/$table.csv" "$here/$side/$table.csv"; done
    fi
done
cmp "$P/before.writes" "$P/seed.writes"
echo "All 43 checks, write targets, pass counts and seed counts agree with the record."
rm -r -- "$P/build"
[[ ${1:-} == --time ]] || exit 0

export YUAMI_WORKLOAD="$P/inputs"
mkdir "$P/bench"
unpack before
cp "$P/source/$N/2026-12-31-propagation/compare.py" "$P/source/$M/probe.rs" "$P/bench/"
python3 -B "$P/source/$M/differential.py" "$P/diffs"
python3 -B "$P/source/$M/frontiers.py" "$P/fronts"
for side in before seed equal; do
    if [[ $side != before ]]; then unpack "$side"; fi
    (
        cd "$P/source"
        cargo build --locked --release -p yu-core --features syntax --lib
        python3 -B "$P/bench/compare.py" --link "$P/build/release" "$P/bench/$side"
        timeout 95 "$P/bench/$side" --report "$P"/{inputs,diffs,fronts}/*.yu \
            "$B"/{together,apart,identity,choose}.yu "$N/2027-01-02-inference-joins/wide.yu" \
            >"$P/$side.reports"
    )
    cmp "$P/before.reports" "$P/$side.reports"
    rm -r -- "$P/source"
done
rm -r -- "$P/build"
unpack before
(cd "$P/source"
 python3 -B "$M/compare_reports.py" "$P/before.reports" "$P/equal.reports"
 time timeout 210 taskset -c "${CPU:-10}" python3 -B "$here/time.py" "$P" | tee "$P/timings.csv")
python3 -B "$here/summary.py" "$P/timings.csv"
