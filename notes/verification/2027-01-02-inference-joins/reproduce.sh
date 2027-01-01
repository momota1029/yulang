#!/usr/bin/env bash
# Run at the repository root. Pass --time for a fresh release comparison.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
df -h "${TMPDIR:-/tmp}"
P=$(mktemp -d -t yu-joins-XXXXXXXX)
trap 'rm -r -- "$P"' EXIT
export CARGO_TARGET_DIR="$P/build" CARGO_PROFILE_DEV_DEBUG=0 CARGO_BUILD_JOBS=6
export LC_ALL=C.UTF-8 YUAMI_CACHE=off YULANG_CACHE=off RUST_MIN_STACK=33554432
unset YUAMI_STANDARD_HEADERS
ulimit -s 32768
N=notes/verification
M=$N/2026-12-31-main-inference
B=$N/2027-01-02-inference-cooccurrence

unpack() {
    mkdir "$P/source"
    bash "$here/archive.sh" "$1" | tar -C "$P/source" -xf -
}

for side in before after; do
    unpack "$side"
    (
        cd "$P/source"
        if [[ $side == before ]]; then
            python3 -B "$M/programs.py" "$P/inputs"
        fi
        source "$N/2027-01-01-inference-cold/paths.sh"
        files+=("$B"/{choose,identity,together,apart}.yu "$here/wide.yu")
        cp "$B/main.rs" crates/yu-core/examples/cooccurrence.rs
        check() {
            cargo build --locked -p yu-core --features syntax --example cooccurrence
            timeout 150 "$P/build/debug/examples/cooccurrence" "${files[@]}" \
                >"$P/$1" 2>"$P/$1.log" || { tail -10 "$P/$1.log" >&2; exit 1; }
        }
        if [[ $side == before ]]; then check plain; fi
        python3 -B "$here/instrument.py" "$P/source"
        check "$side"
        cmp "$P/plain" "$P/$side"
        grep -vE '^J (order|use) ' "$P/$side.log" >"$P/$side.trace"
        awk '/^CASE wide/{exit} $1!="J"' "$P/$side.log" >"$P/first47"
        python3 -B "$B/count.py" "$P/first47" | cmp - "$B/counts.csv"
    )
    rm -r -- "$P/source"
done
cmp "$P/before.trace" "$P/after.trace"
python3 -B "$here/read.py" "$P/before.log" "$P/after.log" "$P/stats"
for table in groups work; do cmp "$P/stats/$table.csv" "$here/$table.csv"; done
echo "All 48 checks, previous counts, opening traces and both tables agree."
rm -r -- "$P/build"
[[ ${1:-} == --time ]] || exit 0

export YUAMI_WORKLOAD="$P/inputs" YUAMI_WIDE_PROBE=1
mkdir "$P/bench"
cp "$N/2026-12-31-propagation/compare.py" "$M/probe.rs" "$P/bench/"
python3 -B "$M/differential.py" "$P/diffs"
python3 -B "$M/frontiers.py" "$P/fronts"
for side in before after; do
    unpack "$side"
    (cd "$P/source" && cargo build --locked --release -p yu-core --features syntax --lib)
    python3 -B "$P/bench/compare.py" --link "$P/build/release" "$P/bench/$side"
    (cd "$P/source"
     timeout 95 "$P/bench/$side" --report "$P"/{inputs,diffs,fronts}/*.yu \
         "$B"/{together,apart,identity,choose}.yu "$here/wide.yu" >"$P/$side.reports")
    rm -r -- "$P/source"
done
cmp "$P/before.reports" "$P/after.reports"
python3 -B "$M/compare_reports.py" "$P/before.reports" "$P/after.reports"
unpack before
(cd "$P/source" && time timeout 230 taskset -c "${CPU:-10}" \
    "$P/bench/before" --pair "$P/bench/after" >"$P/pairs.jsonl")
python3 -B "$M/summary.py" "$P/pairs.jsonl" --suite
python3 -B "$M/summary.py" "$P/pairs.jsonl" --suite --wall
