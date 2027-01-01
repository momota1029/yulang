#!/usr/bin/env bash
# At the repository root, add --time for an uninstrumented release comparison.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
df -h "${TMPDIR:-/tmp}"
P=$(mktemp -d -t yu-hop-XXXXXXXX)
trap 'rm -r -- "$P"' EXIT
export CARGO_TARGET_DIR="$P/build" CARGO_PROFILE_DEV_DEBUG=0 CARGO_BUILD_JOBS=7
export LC_ALL=C.UTF-8 YUAMI_CACHE=off YULANG_CACHE=off RUST_MIN_STACK=33554432
unset YUAMI_STANDARD_HEADERS
ulimit -s 32768
N=notes/verification
M=$N/2026-12-31-main-inference
B=$N/2027-01-02-inference-cooccurrence
U=$N/2027-01-02-inference-upper
G=crates/yu-core/src/effect/nominal/syntax/script/rows/graph

# Keep one source directory per profile. Only the frontier file differs.
mkdir "$P/source"
bash "$here/archive.sh" before | tar -xf - -C "$P/source"
cp "$P/source/$G/frontier.rs" "$P/before.rs"
for side in all blocks; do
    bash "$here/archive.sh" "$side" | tar -xOf - "$G/frontier.rs" >"$P/$side.rs"
done
(
    cd "$P/source"
    python3 -B "$M/programs.py" "$P/inputs"
    source "$N/2027-01-01-inference-cold/paths.sh"
    cp "$B/main.rs" crates/yu-core/examples/upper_count.rs
    for side in original before all blocks; do
        if [[ $side != original ]]; then
            cp "$P/$side.rs" "$G/frontier.rs"
            python3 -B "$here/instrument.py" "$P/source"
        fi
        cargo build --locked -j5 -p yu-core --features syntax --example upper_count
        time timeout 140 "$P/build/debug/examples/upper_count" "${files[@]}" \
            >"$P/$side.check" 2>"$P/$side.events" || { tail -4 "$P/$side.events" | cut -c1-180; exit 1; }
        cmp "$P/original.check" "$P/$side.check"
        if [[ $side != original ]]; then
            awk '/^(CASE|END|BEGIN|SEED|ENDPASS|RAW) / || /^(END|RAW)$/' \
                "$P/$side.events" >"$P/$side.caps"
            cmp "$P/before.caps" "$P/$side.caps"
        fi
    done
)
(cd "$P/source" && python3 -B "$here/read.py" "$P" "$P/stats")
cmp "$here/work.csv" "$P/stats/work.csv"
echo "All checks, cap tables, initial seeds and counts agree with the record."
rm -r -- "$P/source" "$P/build"
[[ ${1:-} == --time ]] || exit 0

export YUAMI_WORKLOAD="$P/inputs"
mkdir "$P/source" "$P/bench"
bash "$here/archive.sh" before | tar -xf - -C "$P/source"
(
    cd "$P/source"
    cp "$N/2026-12-31-propagation/compare.py" "$M/probe.rs" "$P/bench/"
    python3 -B "$M/differential.py" "$P/diffs"
    python3 -B "$M/frontiers.py" "$P/fronts"
    for side in before all blocks; do
        cp "$P/$side.rs" "$G/frontier.rs"
        cargo build --locked --release -p yu-core --features syntax --lib
        python3 -B "$P/bench/compare.py" --link "$P/build/release" "$P/bench/$side"
        timeout 120 "$P/bench/$side" --report "$P"/{inputs,diffs,fronts}/*.yu \
            "$B"/{together,apart,identity,choose}.yu "$N/2027-01-02-inference-joins/wide.yu" \
            >"$P/$side.reports"
        cmp "$P/before.reports" "$P/$side.reports"
    done
    python3 -B "$M/compare_reports.py" "$P/before.reports" "$P/blocks.reports"
    rm -r -- "$P/build"
    for file in time summary; do
        sed 's/"before", "seed", "equal"/"before", "all", "blocks"/' "$U/$file.py" >"$P/$file.py"
    done
    time timeout 210 taskset -c "${CPU:-10}" python3 -B "$P/time.py" "$P" | tee "$P/timings.csv"
    python3 -B "$P/summary.py" "$P/timings.csv"
)
