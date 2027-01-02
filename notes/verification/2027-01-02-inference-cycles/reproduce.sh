#!/usr/bin/env bash
set -euo pipefail
W=$(cd "$(dirname "$0")" && pwd)
V="$W/../2027-01-02-inference-shapes"
E="$W/../2027-01-02-inference-resume"
U="$W/../2027-01-02-inference-upper"
base=1bb6ee4cbfacf8843c61f274e537b4532ac6129f
mode=${1:---summary}
variant=both
case "$mode" in
    --summary|--prepare|--counts|--local|--test|--compare) ;;
    *) exit 2 ;;
esac
repo=$(git rev-parse --show-toplevel)
if [[ $mode != --summary ]]; then df -h "${TMPDIR:-/tmp}"; fi
P=$(mktemp -d -t yu-cycles-XXXXXXXX)
trap 'rm -r -- "$P"' EXIT
source "$V/timing.sh"
if [[ $mode == --summary ]]; then
    python3 -B "$W/totals.py" "$W/counts.csv" >"$P/totals.csv"
    cmp "$W/totals.csv" "$P/totals.csv"
    cat "$P/totals.csv"
    for name in local repeat; do
        echo "$name"
        python3 -B "$W/local-summary.py" "$W/$name.csv" "$W/counts.csv"
    done
    cat "$W/$variant"/{instructions,self}.csv
    tail -1 "$W/$variant/alloc.csv"
    for name in timings reverse retry; do
        echo "$name"
        python3 -B "$P/time-summary.py" "$W/$variant/$name.csv"
    done
    exit 0
fi
export CARGO_TARGET_DIR="$P/build" CARGO_BUILD_JOBS=5 CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0
export YUAMI_CACHE=off YULANG_CACHE=off YUAMI_WORKLOAD="$P/inputs" RUST_MIN_STACK=33554432 LC_ALL=C.UTF-8
unset YUAMI_STANDARD_HEADERS
ulimit -s 32768
mkdir "$P/src" "$P/bench" "$P/probe"
git -C "$repo" archive "$base" |tar -xf - -C "$P/src"
cd "$P/src"
N=notes/verification
M=$N/2026-12-31-main-inference
D=$N/2027-01-02-inference-dots
shape=crates/yu-core/src/effect/nominal/syntax/script/rows/shape.rs
python3 -B "$M/programs.py" "$P/inputs"
cp "$N/2026-12-31-propagation/compare.py" "$M/probe.rs" "$P/bench/"
cp "$P/bench/compare.py" "$P/probe/"

install_candidate() {
    git apply --unidiff-zero "$W/$variant.patch"
    test "$(git hash-object "$shape")" = 42cdca98812e5bb44a0830dcab61646942080fcc
}

instrument() {
    python3 -B "$W/runs.py" "$P"
    python3 -B "$V/trace.py" "$P"
}

prepare_local() {
    install_candidate
    cp "$shape" "$P/new.rs"
    git -C "$repo" archive "$base" -- "$shape" |tar -xf -
    python3 -B "$W/local.py" "$P" "$P/new.rs"
}

case "$mode" in
    --prepare)
        source "$E/alloc.sh"
        instrument
        git -C "$repo" archive "$base" -- "$shape" crates/yu-core/src/lib.rs |tar -xf -
        rm crates/yu-core/src/shape_stats.rs
        prepare_local
        ;;
    --counts)
        instrument
        timeout 610 cargo build --locked -p yu-core --features syntax --lib -j3
        python3 -B "$P/probe/compare.py" --link "$P/build/debug" "$P/bench/counts"
        time timeout 240 "$P/bench/counts" --check >"$P/counts.check" 2>"$P/counts.csv"
        python3 -B "$W/totals.py" "$P/counts.csv" |cmp - "$W/totals.csv"
        ;;
    --local)
        prepare_local
        timeout 820 cargo build --locked --release -p yu-core --features syntax --lib -j3 --target-dir "$P/local"
        python3 -B "$P/probe/compare.py" --link "$P/local/release" "$P/bench/local"
        for name in local repeat; do
            time timeout 200 taskset -c "${CPU:-10}" "$P/bench/local" --check >"$P/$name.check" 2>"$P/$name.csv"
            cat "$P/$name.csv"
            python3 -B "$W/local-summary.py" "$P/$name.csv" "$W/counts.csv"
        done
        cmp "$P/local.check" "$P/repeat.check"
        ;;
    --test)
        install_candidate
        sed "s/'graph::default_shapes::'/'rows::shape::' 'graph::default_shapes::'/" "$E/tests.sh" >"$P/test.sh"
        source "$P/test.sh"
        ;;
    --compare)
        out=$P
        source "$E/build.sh"
        source "$E/alloc.sh"
        source "$E/instructions.sh"
        build_release before
        count_release before
        instructions before
        install_candidate
        build_release "$variant"
        source "$V/inspect.sh"
        python3 -B "$W/solver.py" "$P"
        cat "$out"/{alloc.csv,reports.txt,instructions.csv,self.csv}
        time timeout 340 taskset -c "${CPU:-10}" python3 -B "$P/time.py" "$P" >"$P/timings.csv"
        cat "$P/timings.csv"
        python3 -B "$P/time-summary.py" "$P/timings.csv"
        source "$V/reverse.sh"
        cat "$P/reverse.csv"
        time timeout 340 taskset -c "${CPU:-10}" python3 -B "$P/time.py" "$P" >"$P/retry.csv"
        cat "$P/retry.csv"
        python3 -B "$P/time-summary.py" "$P/retry.csv"
        ;;
esac
