#!/usr/bin/env bash
# Run from the repository. The timing mode includes counts and report comparisons.
set -euo pipefail
repo=$(git rev-parse --show-toplevel)
here=$(cd "$(dirname "$0")" && pwd)
mode=${1:---counts}
case $mode in --summary|--patches|--test|--counts|--time|--paired|--outline|--reads) ;; *) exit 2 ;; esac
base=1af6009aabe8dfaf42821be130e63e885affaf92
if [[ $mode != --summary ]]; then df -h "${TMPDIR:-/tmp}"; fi
P=$(mktemp -d -t yu-field-XXXXXXXX)
trap 'rm -r -- "$P"' EXIT
U="$here/../2027-01-02-inference-upper"
source "$here/timing.sh"
if [[ $mode == --summary ]]; then
    python3 -B "$P/summary.py" "$here/timings.csv"
    python3 -B "$P/summary.py" "$here/paired.csv"
    for side in outline reads; do
        python3 -B "$P/${side}_summary.py" "$here/$side.csv"
    done
    exit 0
fi
export CARGO_TARGET_DIR="$P/build" CARGO_BUILD_JOBS=6 CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0
export YUAMI_CACHE=off YULANG_CACHE=off YUAMI_WORKLOAD="$P/inputs"
export RUST_MIN_STACK=33554432 LC_ALL=C.UTF-8
unset YUAMI_STANDARD_HEADERS
ulimit -s 32768
mkdir "$P/src" "$P/probe" "$P/bench"
git -C "$repo" archive "$base" | tar -xf - -C "$P/src"
cd "$P/src"
N=notes/verification
M=$N/2026-12-31-main-inference
L=$N/2027-01-02-inference-local
T=$N/2027-01-02-inference-retries
R=crates/yu-core/src/effect/nominal/syntax/script/rows
H=$R/source/handler
python3 -B "$M/programs.py" "$P/inputs"
cp "$N/2026-12-31-propagation/compare.py" "$M/probe.rs" "$P/bench/"
cp "$P/bench/compare.py" "$P/probe/"
sed -e '/let checked = lib$/i\                eprintln!("CASE {}", file.file_stem().unwrap().to_str().unwrap());' \
    -e '/println!("{file:?} {checked:?}");/a\                eprintln!("DONE");' \
    "$M/probe.rs" >"$P/probe/probe.rs"

restore_variant() {
    git -C "$repo" archive "$base" -- "$R" "$R.rs" crates/yu-core/src/lib.rs | tar -xf -
    case $1 in
        before) ;;
        marks) git apply --unidiff-zero "$here/marks.patch" ;;
        consume|outline|reads)
            git apply --unidiff-zero "$here/consume.patch"
            if [[ $1 != consume ]]; then git apply --unidiff-zero "$here/$1.patch"; fi
            case $1 in
                consume) expected=ff7e961b4bfc7153220e0c534b9f3651db3711ce ;;
                outline) expected=83887408105b7b82971e9ccd91fb6c53a1eabb1d ;;
                reads) expected=97ce84944933ee8b2eee35ffe2bbdb79480e09f9 ;;
            esac
            test "$(git hash-object "$H/supplied.rs")" = "$expected"
            test "$(git hash-object "$H.rs")" = c9c49d1e190d2e9aaaff4a8c7806b0685503594a
            test "$(git hash-object "$H/supplied/tests.rs")" = ccb789d73d6b6654b3ed4fd6e17ae9308e6dc066
            ;;
    esac
}

if [[ $mode == --test ]]; then
    for side in marks outline reads; do
        restore_variant "$side"
        if [[ $side == marks ]]; then cat "$here/marks-tests.rs" >>"$R/graph/envelope/support.rs"; fi
        timeout 510 cargo test --locked -p yu-core --features syntax --lib -j4 -- \
            'source::handler::supplied::tests::' 'source::handler::fields::inputs::' \
            'graph::envelope::' 'source::recollect::' --test-threads=2
    done
    exit 0
fi
B=$N/2027-01-02-inference-cooccurrence
corpus() {
    timeout 160 "$P/bench/$1" --report "$P"/{inputs,diffs,fronts}/*.yu \
        "$B"/{together,apart,identity,choose}.yu "$N/2027-01-02-inference-joins/wide.yu" \
        "$L"/cases/*.yu "${@:2}" >"$P/$1.reports"
}
if [[ $mode == --paired || $mode == --outline || $mode == --reads ]]; then
    candidate=consume
    summary=summary
    if [[ $mode != --paired ]]; then
        candidate=${mode#--}
        summary=${candidate}_summary
        python3 -B "$M/differential.py" "$P/diffs"
        python3 -B "$M/frontiers.py" "$P/fronts"
    fi
    for side in before "$candidate"; do
        restore_variant "$side"
        timeout 660 cargo build --locked --release -p yu-core --features syntax --lib
        python3 -B "$P/bench/compare.py" --link "$P/build/release" "$P/bench/$side"
        if [[ $mode != --paired ]]; then
            corpus "$side" "$here"/cases/*.yu "$here/equality.yu"
            cmp "$P/before.reports" "$P/$side.reports"
        fi
        nm -SC "$P/bench/$side" | grep -E 'handler::(solve_in|supplied::Attempt>::(finish|reads))$'
    done
    name=${mode#--}
    status=0
    time timeout 300 taskset -c "${CPU:-10}" python3 -B "$P/$name.py" "$P" | tee "$P/$name.csv" || status=$?
    if (( status != 0 )); then
        if [[ $mode != --reads || $status != 124 ]]; then exit "$status"; fi
        echo "Time limit reached. Reporting only complete samples." >&2
    fi
    python3 -B "$P/$summary.py" "$P/$name.csv"
    exit 0
fi
for side in clean before marks consume; do
    if [[ $side != clean ]]; then
        restore_variant "$side"
        python3 -B "$L/instrument.py" "$P/src"
        python3 -B "$T/trace.py" "$P/src"
        python3 -B "$here/trace.py" "$P/src"
    fi
    if [[ $mode == --patches ]]; then continue; fi
    timeout 420 cargo build --locked -p yu-core --features syntax --lib
    python3 -B "$P/probe/compare.py" --link "$P/build/debug" "$P/$side"
    time timeout 140 "$P/$side" --check >"$P/$side.check" 2>"$P/$side.events"
    cmp "$P/clean.check" "$P/$side.check"
done
if [[ $mode == --patches ]]; then restore_variant outline; restore_variant reads; exit 0; fi
python3 -B "$here/read.py" "$P/result" "$P"/{before,marks,consume}.events
for report in pairs work; do cmp "$P/result/$report.csv" "$here/$report.csv"; done
[[ $mode == --time ]] || exit 0

python3 -B "$M/differential.py" "$P/diffs"
python3 -B "$M/frontiers.py" "$P/fronts"
for side in before marks consume; do
    restore_variant "$side"
    timeout 660 cargo build --locked --release -p yu-core --features syntax --lib
    python3 -B "$P/bench/compare.py" --link "$P/build/release" "$P/bench/$side"
    corpus "$side"
    timeout 30 "$P/bench/$side" --report "$here"/cases/*.yu >"$P/$side.extra"
    timeout 30 "$P/bench/$side" --report "$here/equality.yu" >"$P/$side.eq"
    cmp "$P/before.reports" "$P/$side.reports"
    cmp "$P/before.extra" "$P/$side.extra"
done
cmp "$P/before.eq" "$P/consume.eq"
for phase in check script; do
    grep -F "equality.yu $phase " "$P/before.eq" | grep -F '("test", None)'
    grep -F "equality.yu $phase " "$P/marks.eq" | grep -F "(\"test\", Some(\"bool -> 'a -> (bool, ('a | int))\"))"
done
python3 -B "$M/compare_reports.py" "$P/before.reports" "$P/consume.reports"
time timeout 445 taskset -c "${CPU:-10}" python3 -B "$P/time.py" "$P" | tee "$P/timings.csv"
python3 -B "$P/summary.py" "$P/timings.csv"
