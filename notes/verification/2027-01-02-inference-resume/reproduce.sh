#!/usr/bin/env bash
# Each mode uses a private workspace. --compare runs both timing and Callgrind.
set -euo pipefail
repo=$(git rev-parse --show-toplevel)
E=$(cd "$(dirname "$0")" && pwd)
mode=${1:---summary}
case "$mode" in
    --summary|--prepare|--counts|--profile|--test|--compare) ;;
    *) exit 2 ;;
esac
variant=${2:-first}
case "$variant" in seed|first) ;; *) exit 2 ;; esac
base=ddf3c8a66c35999090930424b3159958afd2d905
if [[ $mode != --summary ]]; then df -h "${TMPDIR:-/tmp}"; fi
P=$(mktemp -d -t yu-resume-XXXXXXXX)
trap 'rm -r -- "$P"' EXIT
U="$E/../2027-01-02-inference-upper"
source "$E/timing.sh"
if [[ $mode == --summary ]]; then
    python3 -B "$E/summary.py" "$E"
    cat "$E/cpu.csv"
    for variant in seed first; do
        source "$E/timing.sh"
        cat "$E/$variant/instructions.csv"
        tail -1 "$E/$variant/alloc.csv"
        python3 -B "$P/time-summary.py" "$E/$variant/timings.csv"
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
O=$N/2027-01-02-inference-profile
G=crates/yu-core/src/effect/nominal/syntax/script/rows/graph
python3 -B "$M/programs.py" "$P/inputs"
cp "$N/2026-12-31-propagation/compare.py" "$M/probe.rs" "$P/bench/"
cp "$P/bench/compare.py" "$P/probe/"

install_candidate() {
    git apply --unidiff-zero "$E/$variant.patch"
    if [[ $variant == seed ]]; then
        expected=c74fd88e6aa4c6bec760c07f66c5690d21bd8816
    else
        expected=c6adf81deba295873d299159b37d8073bce630af
    fi
    test "$(git hash-object "$G/envelope.rs")" = "$expected"
    test "$(git hash-object "$G/envelope/tests.rs")" = f8c4b43e439a0893827bf7078237776bdba55dd2
}

case "$mode" in
    --prepare)
        source "$E/alloc.sh"
        python3 -B "$D/trace.py" "$P/src" "$P/probe"
        python3 -B "$D/gates.py" "$P/src" "$P/probe"
        python3 -B "$E/links.py" "$P/src"
        python3 -B "$E/models.py" "$P/src"
        git -C "$repo" archive "$base" -- "$G/envelope.rs" |tar -xf -
        install_candidate
        ;;
    --counts)
        source "$E/observe.sh"
        source "$E/more.sh"
        for name in observe more; do
            python3 -B "$E/collect.py" "$P/$name.events" "$D" "$P/$name-data"
        done
        cmp "$P/observe-data/links.csv" "$P/more-data/links.csv"
        for file in links models replay; do cmp "$E/$file.csv" "$P/more-data/$file.csv"; done
        python3 -B "$E/summary.py" "$P/more-data"
        ;;
    --profile)
        export RUSTFLAGS="-Cforce-frame-pointers=yes" CFLAGS="-fno-omit-frame-pointer"
        export CARGO_PROFILE_RELEASE_DEBUG=line-tables-only
        timeout 800 cargo build --release --locked -p yu-core --features syntax --lib
        source "$E/profile.sh"
        python3 -B "$E/cpu.py" "$P" "$O"
        cat "$P/sites.csv" "$P/shape.csv"
        cat "$P/calls.folded"
        ;;
    --test)
        install_candidate
        source "$E/tests.sh"
        ;;
    --compare)
        source "$E/build.sh"
        source "$E/alloc.sh"
        source "$E/instructions.sh"
        CARGO_BUILD_JOBS=3 build_release before
        count_release before
        install_candidate
        build_release "$variant"
        count_release "$variant"
        cmp "$P/before.check" "$P/$variant.check"
        python3 -B "$P/alloc/count.py" "$P"
        source "$E/reports.sh"
        for side in before "$variant"; do instructions "$side"; done
        python3 -B "$E/instructions.py" "$P" "$variant"
        time timeout 340 taskset -c "${CPU:-10}" python3 -B "$P/time.py" "$P" >"$P/timings.csv"
        cat "$P/timings.csv"
        python3 -B "$P/time-summary.py" "$P/timings.csv"
        ;;
esac
