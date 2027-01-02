#!/usr/bin/env bash
# Run from the repository root. Timing modes write CSV to stdout.
set -euo pipefail
base=23b938ce0ac0c5fdad3afc9591a53e403339073b
mode=${1:-model}
dir=$(cd "$(dirname "$0")" && pwd)
N=notes/verification
W=$N/2027-01-02-inference-supply
G=crates/yu-core/src/effect/nominal/syntax/script/rows/graph
I=$G/operators/inputs.rs
P=$(mktemp -d)
trap 'rm -rf -- "$P"' EXIT
mkdir "$P/src" "$P/bench"
scripts() {
    for script in measure summary; do
        sed "s/\"cells\"/\"$1\"/g" "$W/$script.py" >"$P/bench/$script.py"
    done
}
prefix() {
    python3 -B "$dir/chains.py" "$I" prefix >"$P/prefix.rs"
    rustfmt --edition 2024 --config skip_children=true "$P/prefix.rs"
    git apply "$dir/prefix.patch"
    cmp "$P/prefix.rs" "$I"
}
if [[ $mode == model ]]; then
    (cd lean
     for lemma in Interface Prefix; do
         lean --trust=0 -DwarningAsError=true "$dir/$lemma.lean"
     done)
    python3 -B "$dir/report.py" "$dir" | diff -u "$dir/summary.csv" -
    for part in chains direct; do
        python3 -B "$dir/report.py" "$dir/$part" "--$part" | diff -u "$dir/$part/summary.csv" -
    done
    scripts fused
    python3 -B "$P/bench/summary.py" <"$dir/times.csv" | diff -u "$dir/whole.csv" -
    scripts prefix
    for part in final reverse cpu10; do
        python3 -B "$P/bench/summary.py" <"$dir/$part-times.csv" | diff -u "$dir/$part-whole.csv" -
    done
    git archive "$base" -- "$G" lean/Yulang/RustExposure.lean | tar -xf - -C "$P/src"
    cd "$P/src"
    cp "$I" "$P/prior.rs"
    git apply "$dir/fused.patch"
    cp "$I" "$P/fused.rs"
    prefix
    python3 -B "$dir/observe.py" --direct "$P/prior.rs" "$P/fused.rs"
    python3 -B "$dir/sparse.py" <"$P/prior.rs" >"$P/sparse.rs"
    exit
fi
git archive "$base" | tar -xf - -C "$P/src"
export CARGO_TARGET_DIR="$P/build" CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0
export RUST_MIN_STACK=33554432 YUAMI_CACHE=off YULANG_CACHE=off LC_ALL=C.UTF-8 YUAMI_WORKLOAD="$P/inputs"
unset YUAMI_STANDARD_HEADERS
ulimit -c 0
ulimit -s 32768
cd "$P/src"
cp "$N/2026-12-31-propagation/compare.py" "$N/2027-01-02-inference-demand/probe.rs" "$P/bench/"
source "$N/2027-01-01-inference-cold/paths.sh"
python3 -B "$N/2026-12-31-main-inference/programs.py" "$P/inputs"
build() {
    timeout 780 cargo build --locked -j4 --release -p yu-core --lib --features syntax >&2
    python3 -B "$P/bench/compare.py" --link "$P/build/release" "$P/bench/$1"
}
case $mode in
    lean)
        git apply "$dir/fused.patch"
        cd lean
        export LEAN_NUM_THREADS=2
        lake build --wfail Yulang.RustExposure Yulang.OperatorFold
        lake env lean --trust=0 --run RunRustExposure.lean ;;
    local|chains|direct)
        cp "$I" "$P/prior.rs"
        git apply "$dir/fused.patch"
        cp "$I" "$P/fused.rs"
        flags=()
        expected=$dir
        if [[ $mode == local ]]; then
            cp "$P/prior.rs" "$I"
            python3 -B "$dir/observe.py" "$P/fused.rs"
        else
            flags+=("--$mode")
            expected=$dir/$mode
            if [[ $mode == direct ]]; then prefix; fi
            python3 -B "$dir/observe.py" "--$mode" "$P/prior.rs" "$P/fused.rs"
        fi
        build observe
        taskset -c "${CPU:-4}" timeout 120 "$P/bench/observe" "${files[@]}" 2>"$P/events"
        python3 -B "$dir/report.py" "$P" --read "${flags[@]}" <"$P/events"
        diff -u "$expected/work.csv" "$P/work.csv"
        if [[ $mode == direct ]]; then
            diff -u "$expected/frames.csv" "$P/frames.csv"
            python3 -B "$dir/calls.py" <"$P/events" >&2
        fi ;;
    compare|final|reverse)
        candidate=prefix
        if [[ $mode == compare ]]; then candidate=fused; fi
        scripts "$candidate"
        python3 -B "$W/worker.py" >"$P/bench/probe.rs"
        python3 -B "$dir/cases.py" "$P/inputs"
        for side in before "$candidate"; do
            if [[ $side != before ]]; then git apply "$dir/fused.patch"; fi
            if [[ $side == prefix ]]; then prefix; fi
            build "$side"
            timeout 190 "$P/bench/$side" --check >"$P/$side.check"
            timeout 100 "$P/bench/$side" --report "$P"/inputs/op_*.yu >"$P/$side.out"
        done
        cmp "$P/before.check" "$P/$candidate.check"
        cmp "$P/before.out" "$P/$candidate.out"
        cmp "$dir/diagnostics.txt" "$P/$candidate.out"
        flags=()
        if [[ $mode == reverse ]]; then flags+=(--reverse); fi
        taskset -c "${CPU:-4}" timeout 395 python3 -B "$P/bench/measure.py" "$P/bench" "${flags[@]}" ;;
    *) echo 'expected model, lean, local, chains, direct, compare, final or reverse' >&2; exit 2 ;;
esac
