#!/usr/bin/env bash
# From the repository root. Outputs of builds are private to this run.
set -euo pipefail
base=a989acaa6f4b8c73faa17f346bf30d6afdd3c83d
dir=$(cd "$(dirname "$0")" && pwd)
mode=${1:-model}
(cd lean && lean --trust=0 "$dir/Slots.lean") >&2
python3 -B "$dir/summary.py" < "$dir/times.csv" | diff -u "$dir/summary.csv" -
python3 -B "$dir/verify.py"
P=$(mktemp -d)
trap 'rm -rf -- "$P"' EXIT
mkdir "$P/src" "$P/bench"
N=notes/verification
M=$N/2026-12-31-main-inference
B=$N/2027-01-02-inference-demand
W=$N/2027-01-02-inference-lazy
R=crates/yu-core/src/effect/nominal/syntax/script/rows
G=$R/graph
case $mode in
    model)
        git archive "$base" -- "$R.rs" "$R" | tar -xf - -C "$P/src"
        (cd "$P/src" && git apply "$dir/entry.patch")
        python3 -B "$dir/worker.py" > "$P/bench/probe.rs"
        exit ;;
    usage|compare|test)
        git archive "$base" | tar -xf - -C "$P/src" ;;
    *) echo 'expected model, usage, compare or test' >&2; exit 2 ;;
esac
export CARGO_TARGET_DIR="$P/build" CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0
export RUST_MIN_STACK=33554432 LC_ALL=C.UTF-8 YUAMI_CACHE=off YULANG_CACHE=off YUAMI_WORKLOAD="$P/inputs"
unset YUAMI_STANDARD_HEADERS
ulimit -c 0
ulimit -s 32768
cd "$P/src"
if [[ $mode == test ]]; then
    git apply "$dir/entry.patch"
    cat "$dir/material.rs" "$dir/tests.rs" > "$G/material.rs"
    timeout 510 cargo test --locked -j2 -p yu-core --features syntax --lib -- \
        rows::graph::material::tests:: rows::graph::ports::tests:: \
        rows::graph::bound_support::tests:: rows::opening_program::tests:: --test-threads=1
    exit
fi
python3 -B "$M/programs.py" "$P/inputs"
python3 -B "$W/cases.py" "$P/inputs"
python3 -B "$dir/cases.py" "$P/inputs"
cp "$N/2026-12-31-propagation/compare.py" "$P/bench/"
source "$dir/paths.sh"
build() {
    local profile=$1 output=$2
    shift 2
    timeout 760 cargo build --locked -j4 -p yu-core --features syntax --lib "$@" >&2
    python3 -B "$P/bench/compare.py" --link "$P/build/$profile" "$P/bench/$output"
}
if [[ $mode == usage ]]; then
    git apply "$dir/entry.patch"
    cp "$B/probe.rs" "$P/bench/"
    cp "$dir/shadow.rs" "$G/material.rs"
    sed -i '/^pub(super) struct Flags(u16);/i#[derive(PartialEq)]' "$G/flags.rs"
    sed -i '/^pub(in super::super) struct Occurrence(u8);/i#[derive(PartialEq)]' "$G/arrays/heads.rs"
    build debug probe
    timeout 240 "$P/bench/probe" "${files[@]}" 2>"$P/trace"
    python3 -B "$dir/count.py" < "$P/trace" | diff -u "$dir/counts.csv" -
    python3 -B "$dir/sizes.py" COPY < "$P/trace" | diff -u "$dir/copies.csv" -
    python3 -B "$dir/masks.py" < "$P/trace" | diff -u "$dir/masks.csv" -
    sed -i '/^#\[derive(PartialEq)\]$/d' "$G/flags.rs" "$G/arrays/heads.rs"
    for variant in fields all; do
        sed '/pub(super) fn clear(\&mut self) {/a\        self.report();' "$dir/material.rs" > "$G/material.rs"
        if [[ $variant == all ]]; then
            sed -i 's/^const ALL: bool = false;/const ALL: bool = true;/' "$G/material.rs"
        fi
        cat "$dir/size.rs" >> "$G/material.rs"
        build debug probe
        timeout 240 "$P/bench/probe" "${files[@]}" 2>"$P/trace"
        python3 -B "$dir/sizes.py" SLOTS < "$P/trace" | diff -u "$dir/$variant.csv" -
    done
    exit
fi
python3 -B "$dir/worker.py" > "$P/bench/probe.rs"
for variant in before fields; do
    if [[ $variant == fields ]]; then
        git apply "$dir/entry.patch"
        cp "$dir/material.rs" "$G/material.rs"
    fi
    build release "$variant" --release
    timeout 170 "$P/bench/$variant" --report "$P"/inputs/{extra_,trial_,mix_,limit}*.yu > "$P/$variant.out"
    timeout 170 "$P/bench/$variant" --check > "$P/$variant.check"
    grep '^extra_' "$P/$variant.out" | diff -u "$dir/extra.txt" -
done
cmp "$P/before.out" "$P/fields.out"
cmp "$P/before.check" "$P/fields.check"
taskset -c "${CPU:-4}" timeout 270 python3 -B "$dir/measure.py" "$P/bench"
