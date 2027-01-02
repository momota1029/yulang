#!/usr/bin/env bash
# Choose one experiment. --patches applies and instruments only. --time adds timings.
set -euo pipefail
repo=$(git rev-parse --show-toplevel)
here=$(cd "$(dirname "$0")" && pwd)
experiment=${1:-resume}
mode=${2:---counts}
case $mode in --counts|--patches|--time|--test|--summary) ;; *) exit 2 ;; esac
case $experiment in
    resume)
        base=3d792ff385a71daf58fc650c73e895057020b09f
        variants=(before retry full)
        sides='"before", "retry", "full"'
        ;;
    guard|fused)
        base=5ee19cb1e31908bf0c23739ae22ce21c17fdff64
        variants=(before "$experiment")
        sides="\"before\", \"$experiment\""
        ;;
    *) exit 2 ;;
esac
summarize_timings() {
    sed -e "s/\"before\", \"seed\", \"equal\"/$sides/" \
        -e 's/(cases, "all"),/(cases, "all"), (cases[2:3], "pcatools"), (cases[:2]+cases[3:], "others"),/' \
        "$1" | python3 -B - "$2"
}
if [[ $mode == --summary ]]; then
    file=${experiment}_timing.csv
    if [[ $experiment == resume ]]; then file=timings.csv; fi
    summarize_timings "$here/../2027-01-02-inference-upper/summary.py" "$here/$file"
    exit 0
fi
df -h "${TMPDIR:-/tmp}"
P=$(mktemp -d -t yu-previews-XXXXXXXX)
trap 'rm -r -- "$P"' EXIT
export CARGO_TARGET_DIR="$P/build" CARGO_BUILD_JOBS=8 CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0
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
L=$N/2027-01-02-inference-local
D=crates/yu-core/src/effect/nominal/syntax
python3 -B "$M/programs.py" "$P/inputs"
cp "$N/2026-12-31-propagation/compare.py" "$M/probe.rs" "$P/bench/"
cp "$P/bench/compare.py" "$P/probe/"
sed -e '/let checked = lib$/i\                eprintln!("CASE {}", file.file_stem().unwrap().to_str().unwrap());' \
    -e '/println!("{file:?} {checked:?}");/a\                eprintln!("DONE");' \
    "$M/probe.rs" >"$P/probe/probe.rs"

restore_variant() {
    if [[ -f $D/script/rows/source/preview.rs ]]; then
        rm -- "$D/script/rows/source/preview.rs"
    fi
    git -C "$repo" archive "$base" -- "$D" crates/yu-core/src/lib.rs | tar -xf -
    case $1 in
        full) git apply --unidiff-zero "$here/retry.patch" "$here/full.patch" ;;
        before|control) ;;
        *) git apply --unidiff-zero "$here/$1.patch" ;;
    esac
}

if [[ $mode == --test ]]; then
    restore_variant "${variants[-1]}"
    if [[ $experiment == resume ]]; then git apply --unidiff-zero "$here/test.patch"; fi
    cargo test --locked -p yu-core --features syntax --lib -j4 -- \
        'rows::source::preview::' 'modules::conversions::' 'rows::graph::casts::' \
        'rows::graph::lists::' --test-threads=2
    exit 0
fi

case $experiment in
    resume) counts=(clean before retry full) ;;
    guard) counts=(control guard) ;;
    fused)
        counts=()
        if [[ $mode == --counts ]]; then
            echo "No counts collected for fused. Use --test, --patches or --time." >&2
            exit 2
        fi
        ;;
esac
for side in "${counts[@]}"; do
    if [[ $side != clean ]]; then
        restore_variant "$side"
        python3 -B "$L/instrument.py" "$P/src"
        python3 -B "$here/trace.py" "$P/src"
        if [[ $experiment == guard ]]; then python3 -B "$here/guard_trace.py" "$P/src"; fi
    fi
    if [[ $mode == --patches ]]; then continue; fi
    timeout 440 cargo build --locked -p yu-core --features syntax --lib
    python3 -B "$P/probe/compare.py" --link "$P/build/debug" "$P/probe/$side"
    time timeout 135 "$P/probe/$side" --check >"$P/$side.check" 2>"$P/$side.events"
    cmp "$P/${counts[0]}.check" "$P/$side.check"
done
if [[ $mode == --patches ]]; then
    restore_variant "${variants[-1]}"
    if [[ $experiment == resume ]]; then git apply --unidiff-zero "$here/test.patch"; fi
    exit 0
fi
if [[ $experiment == resume ]]; then
    python3 -B "$here/read.py" "$P/result" "$P"/{before,retry,full}.events
    for report in counts attempts; do cmp "$P/result/$report.csv" "$here/$report.csv"; done
elif [[ $experiment == guard ]]; then
    for side in control guard; do
        python3 -B "$here/read.py" "$P/$side" "$P/$side.events"
    done
    { cat "$P/control/counts.csv"; tail -n +2 "$P/guard/counts.csv"; } >"$P/guard.csv"
    cmp "$P/guard.csv" "$here/guard.csv"
fi
[[ $mode == --time ]] || exit 0

B=$N/2027-01-02-inference-cooccurrence
python3 -B "$M/differential.py" "$P/diffs"
python3 -B "$M/frontiers.py" "$P/fronts"
cases=("$here"/cases/{late,ordered,conflict}.yu)
if [[ $experiment != resume ]]; then cases+=("$here"/cases/{plain,linked/main}.yu); fi
for side in "${variants[@]}"; do
    restore_variant "$side"
    timeout 600 cargo build --locked --release -p yu-core --features syntax --lib
    python3 -B "$P/bench/compare.py" --link "$P/build/release" "$P/bench/$side"
    timeout 120 "$P/bench/$side" --report "$P"/{inputs,diffs,fronts}/*.yu \
        "$B"/{together,apart,identity,choose}.yu "$N/2027-01-02-inference-joins/wide.yu" \
        "$L"/cases/*.yu >"$P/$side.reports"
    timeout 30 "$P/bench/$side" --report "${cases[@]}" >"$P/$side.extra"
    cmp "$P/before.reports" "$P/$side.reports"
    cmp "$P/before.extra" "$P/$side.extra"
done
python3 -B "$M/compare_reports.py" "$P/before.reports" "$P/${variants[-1]}.reports"
sed -e "s/\"before\", \"seed\", \"equal\"/$sides/" \
    -e '/^assert len(inputs) == 20/a inputs["pcatools"] = 24' \
    -e 's/chunks = min(n, 8)/chunks = n if case == "pcatools" else min(n, 8)/' \
    -e 's/%6/%len(orders)/g' "$U/time.py" >"$P/time.py"
time timeout 210 taskset -c "${CPU:-10}" python3 -B "$P/time.py" "$P" | tee "$P/timings.csv"
summarize_timings "$U/summary.py" "$P/timings.csv"
