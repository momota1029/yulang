#!/usr/bin/env bash
# Linux. Keep both builds outside the checkout and remove the scratch space on exit.
set -euo pipefail
repo=$(git rev-parse --show-toplevel)
here=$(cd "$(dirname "$0")" && pwd)
mode=${1:---summary}
base=cd2dca9ddb3112598c63baf854cca4313f8b077d
case $mode in
    --summary|--trace|--prepare|--compare|--test) ;;
    *) exit 2 ;;
esac
if [[ $mode != --summary ]]; then df -h "${TMPDIR:-/tmp}"; fi
P=$(mktemp -d -t yu-dot-XXXXXXXX)
trap 'rm -r -- "$P"' EXIT
U="$here/../2027-01-02-inference-upper"
source "$here/timing.sh"
if [[ $mode == --summary ]]; then
    for phase in initial warm; do
        echo "$phase"
        python3 -B "$here/summary.py" "$here/$phase"
    done
    tail -1 "$here/alloc.csv"
    python3 -B "$P/time-summary.py" "$here/timings.csv"
    exit 0
fi

export CARGO_TARGET_DIR="$P/build" CARGO_BUILD_JOBS=5 CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0
export YUAMI_CACHE=off YULANG_CACHE=off YUAMI_WORKLOAD="$P/inputs" RUST_MIN_STACK=33554432 LC_ALL=C.UTF-8
unset YUAMI_STANDARD_HEADERS
ulimit -s 32768
mkdir "$P/src" "$P/probe" "$P/bench" "$P/alloc"
git -C "$repo" archive "$base" | tar -xf - -C "$P/src"
cd "$P/src"
N=notes/verification
M=$N/2026-12-31-main-inference
G=crates/yu-core/src/effect/nominal/syntax/script/rows/graph
python3 -B "$M/programs.py" "$P/inputs"
cp "$N/2026-12-31-propagation/compare.py" "$M/probe.rs" "$P/bench/"
for sub in probe alloc; do cp "$P/bench/compare.py" "$P/$sub/"; done
python3 -B "$here/alloc.py" "$P" --prepare

install_forward() {
    git apply --unidiff-zero "$here/forward.patch"
    test "$(git hash-object "$G/width.rs")" = 5babf10138b86785b24026b15acede23f8a02a23
    test "$(git hash-object "$G/width/forward.rs")" = 6c6fec007019f5980056debb699219f06699755a
    test "$(git hash-object "$G/width/spreads.rs")" = 64b5f7a12d98cfd1a35cc3a2e69f6d71abe9509b
}

build() {
    timeout 740 cargo build --locked --release -p yu-core --features syntax --lib
    python3 -B "$P/$2/compare.py" --link "$P/build/release" "$P/bench/$1"
}

count_requests() {
    timeout 600 cargo build --locked -p yu-core --features syntax --lib -j3
    python3 -B "$P/alloc/compare.py" --link "$P/build/debug" "$P/bench/$1-alloc"
    time timeout 130 "$P/bench/$1-alloc" --check >"$P/$1-alloc.check" 2>"$P/$1.alloc"
    cmp "$P/before.check" "$P/$1-alloc.check"
}

if [[ $mode == --prepare ]]; then
    python3 -B "$here/trace.py" "$P/src" "$P/probe"
    python3 -B "$here/gates.py" "$P/src" "$P/probe"
    install_forward
    exit 0
elif [[ $mode == --test ]]; then
    install_forward
    source "$here/tests.sh"
    exit 0
fi

build before bench
time timeout 60 taskset -c "${CPU:-10}" "$P/bench/before" --check >"$P/before.check"
if [[ $mode == --compare ]]; then
    count_requests before
    install_forward
    build forward bench
    count_requests forward
    python3 -B "$here/alloc.py" "$P"
    source "$here/reports.sh"
    time timeout 360 taskset -c "${CPU:-10}" python3 -B "$P/time.py" "$P" >"$P/timings.csv"
    cat "$P/timings.csv"
    python3 -B "$P/time-summary.py" "$P/timings.csv"
    exit 0
fi

python3 -B "$here/trace.py" "$P/src" "$P/probe"
build spans probe
time timeout 140 taskset -c "${CPU:-10}" "$P/bench/spans" --trace >"$P/spans.check" 2>"$P/events"
cmp "$P/before.check" "$P/spans.check"
python3 -B "$here/retime.py" "$P/probe"
python3 -B "$P/probe/compare.py" --link "$P/build/release" "$P/bench/retime"
for i in 1 2; do
    time timeout 115 taskset -c "${CPU:-10}" "$P/bench/retime" --trace >"$P/r$i.check" 2>"$P/r$i.events"
    cmp "$P/before.check" "$P/r$i.check"
done
source "$here/combine.sh"
for phase in initial warm; do
    python3 -B "$here/read.py" "$P/$phase-data" "$P/$phase"
    for file in inputs pairs; do cmp "$here/$phase/$file.csv" "$P/$phase-data/$file.csv"; done
done
python3 -B "$here/width.py" "$P/initial" "$P/warm" | cmp - "$here/width.csv"
# Start from the original probe loop. trace.py has already instrumented the library.
sed -i 's/for pass in \[1,0\] {/for pass in 0..=4 {/' "$P/probe/probe.rs"
source "$here/gates.sh"
python3 -B "$here/blockers.py" "$P" "$here"
for phase in initial warm; do
    cmp "$here/$phase/gates.csv" "$P/$phase-gates.csv"
    cp "$P/$phase-gates.csv" "$P/$phase-data/gates.csv"
    python3 -B "$here/summary.py" "$P/$phase-data"
done
