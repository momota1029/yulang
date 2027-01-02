#!/usr/bin/env bash
# From the repository root. All temporary outputs disappear on exit.
set -euo pipefail
mode=${1:-model}
base=a62271d8c38bc7591765832fb3a237d7e745a602
dir=$(cd "$(dirname "$0")" && pwd)
N=notes/verification
R=crates/yu-core/src/effect/nominal/syntax/script/rows
G=$R/graph
H=$G/representations
P=$(mktemp -d)
trap 'rm -rf -- "$P"' EXIT
mkdir "$P/src" "$P/bench"
case "$mode" in
    model)
        (cd lean && for f in Clean Cells; do
            lean --trust=0 -DwarningAsError=true "$dir/$f.lean"
        done)
        python3 -B "$dir/verify.py"
        python3 -B "$dir/replay.py" --group <"$dir/detail.csv" | diff -u "$dir/counts.csv" -
        python3 -B "$dir/summary.py" <"$dir/times.csv" | diff -u "$dir/summary.csv" -
        python3 -B "$dir/summary.py" <"$dir/reverse.csv" | diff -u "$dir/reverse-summary.csv" -
        git archive "$base" -- "$R.rs" "$R" | tar -xf - -C "$P/src"
        (cd "$P/src" && git apply --check "$dir/trace.patch")
        exit ;;
    trace|compare|reverse|local)
        git archive "$base" | tar -xf - -C "$P/src" ;;
    *) echo 'expected model, trace, compare, reverse or local' >&2; exit 2 ;;
esac

# Use the version that added this record, even on a later checkout.
candidate=$(git log --diff-filter=A -1 --format=%H -- "$N/2027-01-02-inference-supply/Cells.lean")
install_candidate() {
    if [[ -n $candidate ]]; then
        git archive "$candidate" -- "$H.rs" "$H/cells.rs" | tar -xf - -C "$P/src"
    else
        cp "$H.rs" "$P/src/$H.rs"
        cp "$H/cells.rs" "$P/src/$H/cells.rs"
    fi
}
export CARGO_TARGET_DIR="$P/build" CARGO_PROFILE_DEV_DEBUG=0 RUST_MIN_STACK=33554432
export YUAMI_CACHE=off YULANG_CACHE=off YUAMI_WORKLOAD="$P/inputs" LC_ALL=C.UTF-8
unset YUAMI_STANDARD_HEADERS
ulimit -s 32768
ulimit -c 0

build() {
    local profile=$1 output=$2
    shift 2
    (cd "$P/src" && timeout 750 cargo build --locked -j4 -p yu-core --features syntax --lib "$@" >&2
        python3 -B "$P/bench/compare.py" --link "$P/build/$profile" "$P/bench/$output")
}

python3 -B "$N/2026-12-31-main-inference/programs.py" "$P/inputs"
cp "$N/2026-12-31-propagation/compare.py" "$N/2027-01-02-inference-demand/probe.rs" "$P/bench/"
source "$N/2027-01-01-inference-cold/paths.sh"
case "$mode" in
    trace)
        build debug before
        (cd "$P/src" && timeout 220 "$P/bench/before" "${files[@]}" 2>"$P/control")
        (cd "$P/src" && git apply "$dir/trace.patch")
        cp "$dir/supply_trace.rs" "$P/src/$G/"
        build debug trace
        (cd "$P/src" && timeout 300 "$P/bench/trace" "${files[@]}" 2>"$P/events")
        grep '^CASE ' "$P/events" | cmp "$P/control" -
        python3 -B "$dir/replay.py" <"$P/events" | diff -u "$dir/detail.csv" - ;;
    local)
        cp "$P/src/$H.rs" "$P/orig.rs"
        install_candidate
        python3 -B "$dir/observe.py" "$P/orig.rs" "$P/src/$H.rs"
        build release observe --release
        (cd "$P/src" && taskset -c "${CPU:-4}" timeout 180 "$P/bench/observe" "${files[@]}" 2>"$P/local.log")
        python3 -B "$dir/local.py" <"$P/local.log" ;;
    compare|reverse)
        python3 -B "$dir/worker.py" >"$P/bench/probe.rs"
        python3 -B "$dir/cases.py" "$P/inputs"
        for variant in before cells; do
            if [[ $variant == cells ]]; then install_candidate; fi
            build release "$variant" --release
            (cd "$P/src"
                timeout 170 "$P/bench/$variant" --check >"$P/$variant.check"
                timeout 170 "$P/bench/$variant" --report "$P"/inputs/cell_*.yu >"$P/$variant.out")
        done
        cmp "$P/before.check" "$P/cells.check"
        cmp "$P/before.out" "$P/cells.out"
        diff -u "$dir/diagnostics.txt" "$P/cells.out"
        flags=()
        if [[ $mode == reverse ]]; then flags+=(--reverse); fi
        (cd "$P/src" && taskset -c "${CPU:-4}" timeout 270 python3 -B "$dir/measure.py" "$P/bench" "${flags[@]}") ;;
esac
