#!/usr/bin/env bash
set -euo pipefail
dir=$(cd "$(dirname "$0")" && pwd)
cd "$(git -C "$dir" rev-parse --show-toplevel)"
df -h "${TMPDIR:-/tmp}"
P=$(mktemp -d "${TMPDIR:-/tmp}/yu-relocate.XXXXXXXX")
P=$(cd "$P" && pwd)
trap 'rm -r -- "$P"' EXIT
trap 'exit 1' HUP INT TERM
export CARGO_TARGET_DIR="$P/build" CARGO_BUILD_JOBS=6 RUST_MIN_STACK=33554432 LC_ALL=C.UTF-8
export YUAMI_CACHE=off YULANG_CACHE=off YUAMI_WORKLOAD="$P/inputs"
unset YUAMI_STANDARD_HEADERS YU_READY_DETAIL YU_POLL YU_CUT YU_CUT_LOG YU_RETAIN YU_SIGNAL YU_BINDERS YU_ORIGIN YU_BOUNDARY YU_WITNESS YU_LIFETIME YU_EXPAND
ulimit -s 32768
ulimit -c 0
N=notes/verification
unset YU_TRIAL YU_FLOW_LOG
cpu=${CPU_MAIN:-10}
rev=21b5c7d4dea7c1613c6e12e04c34fe2846fb4a2b
X=notes/verification/2027-01-02-inference-expand
B=$N/2027-01-02-inference-prefix
mode=${1:-verify}
for file in "$dir"/*.sh; do bash -n "$file"; done
rustfmt --edition 2024 --config skip_children=true --check "$dir"/*.rs
(cd lean && lean --trust=0 -DwarningAsError=true "$dir/Relocate.lean")
mkdir "$P"/{src,trace,bench}
if [[ $mode == run || $mode == basic || $mode == middle ]]; then
    for copy in src trace; do git archive "$rev" | tar xf - -C "$P/$copy"; done
elif [[ $mode == verify ]]; then
    git archive "$rev" crates/yu-core/src | tar xf - -C "$P/trace"
else
    exit 2
fi
python3 -B "$N/2026-12-31-main-inference/programs.py" "$P/inputs"
cp "$N/2026-12-31-propagation/compare.py" "$P/bench/"
python3 -B "$N/2027-01-02-inference-ready/worker.py" | python3 -B "$B/compare.py" flatten >"$P/bench/probe.rs"
python3 -B "$X/install.py" "$P/trace"
mkdir "$P/middle"
cp "$dir"/*.rs "$dir/install.py" "$P/middle/"
patch --batch --fuzz=0 -s -d "$P/middle" -p1 < "$dir/no-closing.patch"
cp -r "$P/middle" "$P/basic"
patch --batch --fuzz=0 -s -d "$P/basic" -p1 < "$dir/basic.patch"
if [[ $mode == basic || $mode == middle ]]; then
    python3 -B "$P/$mode/install.py" "$P/trace"
else
    python3 -B "$dir/install.py" "$P/trace"
fi
export PYTHONPATH="$PWD/$X"
if [[ $mode == verify ]]; then
    cp "$dir/regions.csv" "$P/"
    python3 -B "$dir/stats.py" "$P"
    cmp "$P/summary.csv" "$dir/summary.csv"
    bash "$dir/check.sh" "$P"
    exit 0
fi
for name in base trial;do
    (
        if [[ $name == base ]]; then cd "$P/src"; else cd "$P/trace"; fi
        timeout 900 cargo build --release --locked -j6 -p yu-core --lib --features syntax
        python3 -B "$P/bench/compare.py" --link "$P/build/release" "$P/bench/$name"
        timeout 120 "$P/bench/$name" --check > "$P/$name.check"
        cmp "$P/base.check" "$P/$name.check"
    )
done
if [[ -n ${OUTPUT_DIR:-} ]]; then
    mkdir "$OUTPUT_DIR"
    OUTPUT_DIR=$(cd "$OUTPUT_DIR" && pwd)
fi
cd "$P/src"
bash "$dir/check.sh" "$P" base trial
python3 -B "$dir/fixtures.py" "$P"
for kind in events clock; do
    YU_EXPAND=$kind taskset -c "$cpu" timeout 150 "$P/bench/trial" --sample \
        > "$P/$kind.time" 2> "$P/$kind.log"
done
mv "$P/events.log" "$P/raw.log"
python3 -B "$dir/extract.py" "$P"
python3 -B "$dir/stats.py" "$P"
grep '^2,[^,]*,total,' "$P/summary.csv"
if [[ -n ${OUTPUT_DIR:-} ]]; then
    cp "$P"/*.csv "$P/checks.txt" "$OUTPUT_DIR/"
fi
