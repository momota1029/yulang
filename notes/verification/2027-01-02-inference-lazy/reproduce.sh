#!/usr/bin/env bash
# Run from the repository root. Only the generated timing CSV uses stdout.
set -euo pipefail
base=d6d7968ad5e95c5354ecf5f7564ed9cf494f8740
dir=$(cd "$(dirname "$0")" && pwd)
mode=${1:-model}
(cd lean && lean --trust=0 "$dir/Columns.lean") >&2
python3 -B "$dir/summary.py" < "$dir/times.csv" | diff -u "$dir/summary.csv" -
python3 -B "$dir/summary.py" < "$dir/confirm.csv" | diff -u "$dir/paired.csv" -
P=$(mktemp -d)
trap 'rm -rf -- "$P"' EXIT
mkdir "$P/src" "$P/probe"
N=notes/verification
M=$N/2026-12-31-main-inference
B=$N/2027-01-02-inference-demand
S=crates/yu-core/src/effect/nominal/syntax/script
case $mode in
    model) git archive "$base" -- "$S/rows" "$S/rows.rs" "$S/expression.rs" | tar -xf - -C "$P/src"
           cp -r "$P/src" "$P/usage"
           (cd "$P/usage"; git apply "$OLDPWD/$B/usage.patch"; git apply "$dir/watch.patch")
           (cd "$P/src"; for patch in projection index relay pending; do git apply "$dir/$patch.patch"; done
            python3 -B "$dir/audit.py")
           exit ;;
    usage|audit|compare) git archive "$base" | tar -xf - -C "$P/src" ;;
    *) echo 'expected model, usage, audit or compare' >&2; exit 2 ;;
esac
export CARGO_TARGET_DIR="$P/build" CARGO_PROFILE_DEV_DEBUG=0 RUST_MIN_STACK=33554432
export YUAMI_CACHE=off YULANG_CACHE=off YUAMI_WORKLOAD="$P/inputs" LC_ALL=C.UTF-8
unset YUAMI_STANDARD_HEADERS NO_SLICE
ulimit -c 0
ulimit -s 32768
cd "$P/src"
python3 -B "$M/programs.py" "$P/inputs"
python3 -B "$dir/cases.py" "$P/inputs"
cp "$N/2026-12-31-propagation/compare.py" "$P/probe/"
source "$N/2027-01-01-inference-cold/paths.sh"
build() {
    local profile=$1 worker=$2
    shift 2
    timeout 750 cargo build --locked -j4 -p yu-core --features syntax --lib "$@" >&2
    python3 -B "$P/probe/compare.py" --link "$P/build/$profile" "$P/probe/$worker"
}
if [[ $mode == usage ]]; then
    git apply "$B/usage.patch"
    git apply "$dir/watch.patch"
    cp "$B/probe.rs" "$P/probe/"
    build debug check
    {
        sed -n '796,802p' lib/std/yumark/typeset.yu
        echo 'our left x = cm_subarray(x).0'
        echo 'our right x = cm_subarray(x).1'
    } > "$P/font.yu"
    cp "$B/triangle.yu" "$P/tri.yu"
    timeout 180 "$P/probe/check" "${files[@]}" "$P/font.yu" "$P/tri.yu" 2>"$P/trace"
    python3 -B "$B/count.py" <"$P/trace" | diff -u "$B/counts.csv" -
    python3 -B "$dir/count.py" <"$P/trace" | diff -u "$dir/counts.csv" -
    python3 -B "$dir/count.py" --roots <"$P/trace" | diff -u "$dir/roots.csv" -
    exit
fi
extra=("$P/inputs"/{read4,whole4,read32,whole32,read128,whole128}.yu)
extra+=("$P/inputs"/trial_{alias,branches,effect,escape,first,last,later,list,multiple,named,spread}.yu)
if [[ $mode == audit ]]; then
    cp "$B/probe.rs" "$P/probe/"
else
    python3 -B "$dir/worker.py" > "$P/probe/probe.rs"
fi
for side in before scan index relay fixed; do
    case $side in
        before) if [[ $mode == audit ]]; then continue; fi ;;
        scan) git apply "$dir/projection.patch" ;;
        index) git apply "$dir/index.patch" ;;
        relay) git apply "$dir/relay.patch" ;;
        fixed) git apply "$dir/pending.patch" ;;
    esac
    if [[ $mode == audit ]]; then
        cp "$S/rows.rs" "$P/rows.rs"
        cp "$S/rows/source/handler.rs" "$P/handler.rs"
        cp "$S/rows/graph/direct.rs" "$P/direct.rs"
        python3 -B "$dir/audit.py"
        build debug check
        if [[ $side == scan ]]; then
            NO_SLICE=1 timeout 180 "$P/probe/check" "${files[@]}" "${extra[@]}" 2>"$P/eager"
        fi
        timeout 180 "$P/probe/check" "${files[@]}" "${extra[@]}" 2>"$P/active"
        expected=sizes
        if [[ $side == fixed ]]; then expected=fixed; fi
        python3 -B "$dir/sizes.py" "$P/eager" "$P/active" | diff -u "$dir/$expected.csv" -
        mv "$P/rows.rs" "$S/rows.rs"
        mv "$P/handler.rs" "$S/rows/source/handler.rs"
        mv "$P/direct.rs" "$S/rows/graph/direct.rs"
        continue
    fi
    build release "$side" --release
    run=(timeout 140 "$P/probe/$side")
    "${run[@]}" --report "$P"/inputs/trial_*.yu >"$P/$side.reports"
    cmp "$dir/examples.txt" "$P/$side.reports"
    "${run[@]}" --check >"$P/$side.check"
    cmp "$P/before.check" "$P/$side.check"
    "${run[@]}" --report "$P"/inputs/limit*.yu >"$P/$side.limits"
    "${run[@]}" --report "$P"/inputs/mix_*.yu >"$P/$side.mix"
    case $side in
        before|fixed) cmp "$dir/limits.txt" "$P/$side.limits"
                      cmp "$P/before.mix" "$P/$side.mix" ;;
        *) cmp "$dir/unadjusted.txt" "$P/$side.limits"
           cmp "$P/scan.mix" "$P/$side.mix" ;;
    esac
done
if [[ $mode == compare ]]; then
    python3 -B "$dir/compare_reports.py" "$P" | diff -u "$dir/reports.csv" -
    trial=()
    if [[ ${2:-} == confirm ]]; then trial=(confirm); fi
    taskset -c "${CPU:-4}" timeout 300 python3 -B "$dir/measure.py" "$P/probe" "${trial[@]}"
fi
