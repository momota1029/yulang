#!/usr/bin/env bash
# No builds or timed checks by default. run rebuilds the timing series
# (three instrumented binaries and the two clean comparisons with a shared base).
set -euo pipefail
dir=$(cd "$(dirname "$0")" && pwd)
root=$(git -C "$dir" rev-parse --show-toplevel)
base=0ebff2510e3b7af5e4c3bb4d0bfa507188ae0b8f
cd "$root"
scratch=${TMPDIR:-/tmp}
df -h "$scratch"
P=$(mktemp -d "$scratch/yuami-program.XXXXXXXX")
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
python3 -B "$N/2026-12-31-main-inference/programs.py" "$P/inputs"
python3 -B "$N/2027-01-02-inference-operator-slice/cases.py" "$P/inputs"
python3 -B "$dir/examples.py" "$P/inputs"
diff -u <(cd "$P/inputs" && printf '%s\n' op_*.yu) <(awk '$2=="check"{print $1}' "$dir/checks.txt")

# Each variant starts from the original sources. Never patch a checkout.
prepare() (
    local variant=$1 dest=$2
    shift 2
    mkdir "$dest"
    git archive "$base" "$@" | tar -xf - -C "$dest"
    cd "$dest"
    local options=()
    case $variant in
        group|profile-plan) git apply "$dir/group.patch"; options=(--apply) ;;
        atom|profile-atom) git apply "$dir/atom.patch"; options=(--component) ;;
    esac
    if [[ $variant == profile* ]]; then
        python3 -B "$dir/observe.py" "$dest" "${options[@]}"
    fi
)

if [[ ${1:-verify} == verify ]]; then
    (cd lean && for model in Dispatch Binding Overlap; do
        lean --trust=0 -DwarningAsError=true "$dir/$model.lean"
    done)
    for mode in profile profile-plan profile-atom; do
        prepare "$mode" "$P/$mode" crates/yu-core/src
        python3 -B "$dir/phases.py" <"$dir/$mode.csv" | cmp - "$dir/$mode-summary.csv"
    done
    python3 -B "$dir/phases.py" <"$dir/profile-repeat.csv" | cmp - "$dir/profile-repeat-summary.csv"
    for mode in group atom atom-repeat; do
        python3 -B "$dir/pairs.py" <"$dir/$mode.csv" | cmp - "$dir/$mode-summary.csv"
    done
    for mode in overlap overlap-repeat; do
        python3 -B "$dir/overlap.py" <"$dir/$mode.csv" | cmp - "$dir/$mode-summary.csv"
        python3 -B "$dir/trigger.py" <"$dir/$mode.csv" | cmp - "$dir/${mode/overlap/trigger}.csv"
    done
    python3 -B "$dir/overview.py" "$dir" | cmp - "$dir/overview.csv"
    exit
fi
[[ $1 == run ]] || exit 2
mkdir "$P/bench"
cp "$N/2026-12-31-propagation/compare.py" "$P/bench/"
prepare base "$P/src"

build() (
    cd "$1"
    shift
    timeout 650 cargo build --release --locked -j6 -p yu-core --lib --features syntax
    python3 -B "$dir/worker.py" "$@" >"$P/bench/probe.rs"
    python3 -B "$P/bench/compare.py" --link "$P/build/release" "$P/bench/$mode"
)

paired() {
    local series=$1 core=$2 count=$3
    shift 3
    taskset -c "$core" timeout 225 python3 -B "$dir/pairs.py" "$P/bench" "$mode" "$count" "$@" >"$P/$series.csv"
    python3 -B "$dir/pairs.py" <"$P/$series.csv"
}

traces() {
    local series=$1 core=$2
    (cd "$P/src"
     for i in 0 1 2 3; do
         taskset -c "$core" timeout 95 "$P/bench/$mode" --sample >"$P/$series.$i"
     done)
    python3 -B "$dir/phases.py" "$P/$series."{0,1,2,3} >"$P/$series.csv"
    python3 -B "$dir/phases.py" <"$P/$series.csv"
    if [[ $mode == profile-atom ]]; then
        local table=overlap
        if [[ $series == profile-repeat ]]; then table=overlap-repeat; fi
        python3 -B "$dir/overlap.py" "$P/$series."{0,1,2,3} >"$P/$table.csv"
        python3 -B "$dir/overlap.py" <"$P/$table.csv"
        python3 -B "$dir/trigger.py" <"$P/$table.csv"
    fi
    rm -- "$P/$series."{0,1,2,3}
}

for mode in base profile group profile-plan atom profile-atom; do
    if [[ $mode == profile* ]]; then
        prepare "$mode" "$P/archive"
        build "$P/archive" --trace
        traces "$mode" "${CPU:-10}"
        rm -r -- "$P/archive"
        continue
    fi
    if [[ $mode != base ]]; then (cd "$P/src" && git apply "$dir/$mode.patch"); fi
    build "$P/src"
    (cd "$P/src"
     timeout 100 "$P/bench/$mode" --check >"$P/$mode.check"
     timeout 100 "$P/bench/$mode" --report "$P"/inputs/op_*.yu >"$P/$mode.report"
     cmp "$P/base.check" "$P/$mode.check"
     cmp "$dir/checks.txt" "$P/$mode.report"
     sha256sum "$P/$mode.check"
     if [[ $mode != base ]]; then
         paired "$mode" "${CPU:-10}" 3
         git apply -R "$dir/$mode.patch"
     fi)
done
mode=atom
(cd "$P/src" && paired atom-repeat "${REPEAT_CPU:-4}" 5 --reverse)
mode=profile-atom
traces profile-repeat "${TRACE_CPU:-6}"
python3 -B "$dir/overview.py" "$P"
