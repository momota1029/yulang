#!/usr/bin/env bash
set -euo pipefail
dir=$(cd "$(dirname "$0")" && pwd)
cd "$(git -C "$dir" rev-parse --show-toplevel)"
mode=${1:-verify}
[[ $mode == verify || $mode == run ]]
df -h "${TMPDIR:-/tmp}"
P=$(mktemp -d "${TMPDIR:-/tmp}/yu-reads.XXXXXXXX")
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
rev=6a1e4f78bcd16eaf7cbb5be8adc47be7131c0609
X=$N/2027-01-02-inference-expand
R=$N/2027-01-02-inference-relocate
L=$N/2027-01-02-inference-labels
B=$N/2027-01-02-inference-prefix
export PYTHONPATH="$PWD/$R:$PWD/$X"
unset YU_READS
for file in "$dir"/*.sh;do bash -n "$file";done
rustfmt --edition 2024 --config skip_children=true --check "$dir"/*.rs
(cd lean && lean --trust=0 -DwarningAsError=true "$dir/Reads.lean")
mkdir "$P"/{src,trace,bench,back}
if [[ $mode == run ]];then
    for copy in src trace;do git archive "$rev"|tar xf - -C "$P/$copy";done
fi
python3 -B "$N/2026-12-31-main-inference/programs.py" "$P/inputs"
cp "$N/2026-12-31-propagation/compare.py" "$P/bench/"
python3 -B "$N/2027-01-02-inference-ready/worker.py" | python3 -B "$B/compare.py" flatten >"$P/bench/probe.rs"

cp "$dir"/{scratch.py,scratch.rs,install.py,pilot.rs} "$P/back/"
patch -s --batch --fuzz=0 -d "$P/back" -p1 <"$dir/initial.patch"

install_probe() {
    # Recreate the instrumented crate from the pinned source for v1 and early.
    # Late changes only the placement of the early probe and visit bookkeeping.
    if [[ $1 == late ]];then
        python3 -B "$dir/late.py" "$P/trace"
        return
    fi
    local source=$dir x
    if [[ $1 == v1 ]];then source=$P/back;fi
    if [[ -d $P/trace/crates/yu-core/src ]];then rm -r -- "$P/trace/crates/yu-core/src";fi
    git archive "$rev" crates/yu-core/src | tar xf - -C "$P/trace"
    for x in "$X" "$R" "$L";do python3 -B "$x/install.py" "$P/trace";done
    python3 -B "$source/scratch.py" "$P/trace"
    python3 -B "$source/install.py" "$P/trace"
}

if [[ $mode == verify ]];then
    for name in v1 early late;do install_probe "$name";done
    python3 -B "$dir/origins.py" "$P/trace"
    bash "$dir/cases.sh" "$P"
    cp "$dir"/*.csv "$P/"
    cp "$dir/diagnostics.txt" "$P/base.focus"
    (cd "$P"; grep '  base.focus$' "$dir/checks.txt" | sha256sum -c -)
    python3 -B - "$dir" <<'PYCODE'
import sys
from pathlib import Path
for script in Path(sys.argv[1]).glob("*.py"):
    compile(script.read_text(), str(script), "exec")
PYCODE
    python3 -B "$dir/stats.py" "$P" >"$P/summary.txt"
    cmp "$P/summary.txt" "$dir/summary.txt"
    exit 0
fi
if [[ -n ${OUTPUT_DIR:-} ]];then
    mkdir "$OUTPUT_DIR"
    OUTPUT_DIR=$(cd "$OUTPUT_DIR" && pwd)
fi

build_probe() (
    local name=$1
    if [[ $name == base ]];then cd "$P/src";else cd "$P/trace";fi
    timeout 900 cargo build --release --locked -j6 -p yu-core --lib --features syntax
    python3 -B "$P/bench/compare.py" --link "$P/build/release" "$P/bench/$name"
    timeout 150 "$P/bench/$name" --check >"$P/$name.check"
    cmp "$P/base.check" "$P/$name.check"
)

study_probe() (
    local name=$1
    cd "$P/src"
    PROBE=$name bash "$dir/cases.sh" "$P" base compare count
    (cd "$P"; sha256sum base.check base.focus base.report >checks.txt)
    YU_READS=count timeout 150 "$P/bench/$name" --check >"$P/count.check" 2>"$P/count.log"
    cmp "$P/base.check" "$P/count.check"
    YU_READS=compare YU_EXPAND=events taskset -c "$cpu" timeout 150 "$P/bench/$name" --sample \
        >"$P/events.time" 2>"$P/details.log"
    # Match all three event streams against the same ordinary call timings.
    if [[ $name == v1 ]];then
        YU_READS=off YU_EXPAND=clock taskset -c "$cpu" timeout 150 "$P/bench/$name" --sample \
            >"$P/clock.time" 2>"$P/clock.log"
    fi
    python3 -B "$dir/collect.py" "$P"
    if [[ $name != late ]];then
        python3 -B "$dir/stats.py" "$P" >"$P/$name-summary.txt"
        cp "$P/controls.csv" "$P/$name-controls.csv"
        cp "$P/mapping.csv" "$P/$name-mapping.csv"
    fi
)

build_probe base
for name in v1 early late;do
    install_probe "$name"
    build_probe "$name"
    study_probe "$name"
done
cd "$P/src"
YU_READS=apply timeout 150 "$P/bench/late" --check >"$P/apply.check"
cmp "$P/base.check" "$P/apply.check"
for before in early base;do
    YU_READS=apply taskset -c "$cpu" timeout 180 "$P/bench/$before" --pair "$P/bench/late" >"$P/pair.jsonl"
    python3 -B "$dir/../2027-01-02-inference-labels/pair.py" "$P"
    mv "$P/timing.csv" "$P/$before.csv"
done
python3 -B "$dir/origins.py" "$P/trace"
build_probe origin
mapfile -t files < <(python3 -B "$dir/attribute.py" "$P" paths)
[[ ${#files[@]} == 43 ]]
timeout 150 "$P/bench/base" --focus "${files[@]}" >"$P/all.focus" 2>"$P/all.details"
YU_READS=compare YU_EXPAND=events timeout 150 "$P/bench/origin" --focus "${files[@]}" >"$P/origin.focus" 2>"$P/origin.details"
cmp "$P/all.focus" "$P/origin.focus"
cp "$P/base.focus" "$P/diagnostics.txt"
(cd "$P"; sha256sum all.focus >>checks.txt)
python3 -B "$dir/attribute.py" "$P"
python3 -B "$dir/stats.py" "$P" |tee "$P/summary.txt"
if [[ -n ${OUTPUT_DIR:-} ]];then
    cp "$P"/*.csv "$P"/{summary,checks,v1-summary,early-summary,diagnostics}.txt "$OUTPUT_DIR/"
fi
