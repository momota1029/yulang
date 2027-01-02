#!/usr/bin/env bash
set -euo pipefail
V=$(cd "$(dirname "$0")" && pwd)
E="$V/../2027-01-02-inference-resume"
U="$V/../2027-01-02-inference-upper"
base=a4a062f7b4740c1f684242affe740e3295196cf3
mode=${1:---summary}
variant=${2:-split}
case "$variant" in first|split|free) ;; *) exit 2 ;; esac
case "$mode" in
    --summary|--prepare|--counts|--test|--compare) ;;
    *) exit 2 ;;
esac
repo=$(git rev-parse --show-toplevel)
if [[ $mode != --summary ]]; then df -h "${TMPDIR:-/tmp}"; fi
P=$(mktemp -d -t yu-shapes-XXXXXXXX)
trap 'rm -r -- "$P"' EXIT
if [[ $mode == --summary ]]; then
    python3 -B "$V/totals.py" "$V/counts.csv" >"$P/totals.csv"
    cmp "$V/totals.csv" "$P/totals.csv"
    cat "$P/totals.csv"
    for variant in first split free; do
        echo "$variant"
        if [[ $variant != free ]]; then
            cat "$V/$variant"/{instructions,self}.csv
            tail -1 "$V/$variant/alloc.csv"
        fi
        if [[ -f $V/$variant/timings.csv ]]; then
            source "$V/timing.sh"
            for file in timings reverse; do
                if [[ $variant == free && $file == reverse ]]; then continue; fi
                echo "$file"
                python3 -B "$P/time-summary.py" "$V/$variant/$file.csv"
            done
        fi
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
    git apply --unidiff-zero "$V/$variant.patch"
    if [[ $variant == first ]]; then
        expected=04ce7ca9f309868b1711674a632b40529d8e4e1e
    elif [[ $variant == split ]]; then
        expected=d1ec1331d662a8cc828c82e378394e2979bd4af1
    else
        expected=81febd08ebfa249100ae00f7bb462105d6da5056
    fi
    test "$(git hash-object "$shape")" = "$expected"
}

case "$mode" in
    --prepare)
        source "$E/alloc.sh"
        source "$V/timing.sh"
        python3 -B "$V/trace.py" "$P"
        git -C "$repo" archive "$base" -- "$shape" |tar -xf -
        install_candidate
        ;;
    --counts)
        python3 -B "$V/trace.py" "$P"
        timeout 610 cargo build --locked -p yu-core --features syntax --lib -j3
        python3 -B "$P/probe/compare.py" --link "$P/build/debug" "$P/bench/counts"
        time timeout 240 "$P/bench/counts" --check >"$P/counts.check" 2>"$P/counts.csv"
        cmp "$V/counts.csv" "$P/counts.csv"
        python3 -B "$V/totals.py" "$P/counts.csv"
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
        if [[ $variant != free ]]; then
            count_release before
            instructions before
        fi
        install_candidate
        build_release "$variant"
        if [[ $variant == free ]]; then
            source "$E/reports.sh"
        else
            source "$V/inspect.sh"
            cat "$out"/{alloc.csv,reports.txt,instructions.csv,self.csv}
        fi
        nm -CS "$P/bench/$variant" |grep -E 'rows::shape::Classes.*merge'
        if [[ $variant != first ]]; then
            source "$V/timing.sh"
            time timeout 340 taskset -c "${CPU:-10}" python3 -B "$P/time.py" "$P" >"$P/timings.csv"
            cat "$P/timings.csv"
            python3 -B "$P/time-summary.py" "$P/timings.csv"
            if [[ $variant == split ]]; then
                source "$V/reverse.sh"
                cat "$P/reverse.csv"
            fi
        fi
        ;;
esac
