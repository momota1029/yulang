#!/usr/bin/env bash
set -euo pipefail
dir=$(cd "$(dirname "$0")" && pwd)
cd "$(git -C "$dir" rev-parse --show-toplevel)"
mode=${1:-verify}
[[ $mode == verify || $mode == run || $mode == initial ]]
df -h "${TMPDIR:-/tmp}"
P=$(mktemp -d "${TMPDIR:-/tmp}/yu-label.XXXXXXXX")
P=$(cd "$P" && pwd)
trap 'rm -r -- "$P"' EXIT
trap 'exit 1' HUP INT TERM
export CARGO_TARGET_DIR="$P/build" CARGO_BUILD_JOBS=6 RUST_MIN_STACK=33554432 LC_ALL=C.UTF-8
export YUAMI_CACHE=off YULANG_CACHE=off YUAMI_WORKLOAD="$P/inputs"
unset YUAMI_STANDARD_HEADERS YU_READY_DETAIL YU_POLL YU_CUT YU_CUT_LOG YU_RETAIN YU_SIGNAL YU_BINDERS YU_ORIGIN YU_BOUNDARY YU_WITNESS YU_LIFETIME YU_EXPAND YU_LABEL YU_TRIAL YU_FLOW_LOG
ulimit -s 32768
ulimit -c 0
N=notes/verification
cpu=${CPU_MAIN:-10}
rev=24329be3dabdf21f3e03af9cc9e291ccab15b5ce
X=$N/2027-01-02-inference-expand
R=$N/2027-01-02-inference-relocate
D=$N/2027-01-02-inference-labels
S=crates/yu-core/src/effect/nominal/syntax/script
B=$N/2027-01-02-inference-prefix
fix=dc17505eb44e09debf54e8a77a2d78fb23aa6119
export PYTHONPATH="$PWD/$R:$PWD/$X"
for file in "$dir"/*.sh; do bash -n "$file"; done
rustfmt --edition 2024 --config skip_children=true --check "$dir"/*.rs
for name in Flow Labels;do
    (cd lean && lean --trust=0 -DwarningAsError=true "$dir/$name.lean")
done
mkdir "$P"/{src,trace,bench}
if [[ $mode == verify ]];then
    git archive "$rev" crates/yu-core/src | tar xf - -C "$P/trace"
else
    for copy in src trace;do git archive "$rev"|tar xf - -C "$P/$copy";done
fi
python3 -B "$N/2026-12-31-main-inference/programs.py" "$P/inputs"
cp "$N/2026-12-31-propagation/compare.py" "$P/bench/"
python3 -B "$N/2027-01-02-inference-ready/worker.py" | python3 -B "$B/compare.py" flatten >"$P/bench/probe.rs"
python3 -B "$X/install.py" "$P/trace"
python3 -B "$R/install.py" "$P/trace"
mkdir "$P/initial"
cp "$D"/*.rs "$D/install.py" "$P/initial/"
patch --batch --fuzz=0 -s -d "$P/initial" -p1 <"$D/initial.patch"
if [[ $mode == initial ]];then
    python3 -B "$P/initial/install.py" "$P/trace"
else
    python3 -B "$D/install.py" "$P/trace"
fi
mkdir "$P/fixed"
if [[ $mode == run ]];then git archive "$rev" | tar xf - -C "$P/fixed";fi
git archive "$fix" "$S"/{scalar_calls.rs,scalar_calls/inline.rs,scalar_calls/tests.rs,effects/ports.rs} | tar xf - -C "$P/fixed"
if [[ $mode == verify ]];then
    bash "$dir/cases.sh" "$P"
    cp "$dir"/{plans,census,controls,timing,inline,busy}.csv "$dir"/{base,fixed}.wide "$P/"
    python3 -B "$dir/stats.py" "$P" >"$P/summary.txt"
    cmp "$P/summary.txt" "$dir/summary.txt"
    exit 0
fi
if [[ -n ${OUTPUT_DIR:-} ]]; then
    mkdir "$OUTPUT_DIR"
    OUTPUT_DIR=$(cd "$OUTPUT_DIR" && pwd)
fi
for name in base trial fixed;do
    if [[ $name == fixed && $mode == initial ]];then break;fi
    (
        case $name in
            base) cd "$P/src";;
            trial) cd "$P/trace";;
            fixed) cd "$P/fixed";;
        esac
        timeout 900 cargo build --release --locked -j6 -p yu-core --lib --features syntax
        python3 -B "$P/bench/compare.py" --link "$P/build/release" "$P/bench/$name"
        timeout 150 "$P/bench/$name" --check >"$P/$name.check"
        cmp "$P/base.check" "$P/$name.check"
    )
done
cd "$P/src"
if [[ $mode == run ]];then
    bash "$dir/cases.sh" "$P" base trial fixed
fi
for kind in events clock;do
    YU_EXPAND=$kind taskset -c "$cpu" timeout 125 "$P/bench/trial" --sample \
        >"$P/obs.$kind.time" 2>"$P/$kind.log"
done
mv "$P/events.log" "$P/details.log"
if [[ $mode == initial ]];then
    awk -f "$dir/initial.awk" "$P/details.log" | tee "$P/initial.csv"
    if [[ -n ${OUTPUT_DIR:-} ]];then cp "$P/initial.csv" "$OUTPUT_DIR/";fi
    exit 0
fi
(cd "$P";sha256sum base.check base.report base.focus >checks.txt)
python3 -B "$dir/measure.py" "$P"
taskset -c "$cpu" timeout 180 "$P/bench/base" --pair "$P/bench/fixed" >"$P/pair.jsonl"
python3 -B "$dir/pair.py" "$P"
python3 -B "$dir/stats.py" "$P" | tee "$P/summary.txt"
if [[ -n ${OUTPUT_DIR:-} ]];then
    cp "$P"/*.csv "$P"/{checks,summary}.txt "$P"/{base,fixed}.wide "$OUTPUT_DIR/"
fi
