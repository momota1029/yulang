#!/usr/bin/env bash
set -euo pipefail
dir=$(cd "$(dirname "$0")" && pwd)
cd "$(git -C "$dir" rev-parse --show-toplevel)"
df -h "${TMPDIR:-/tmp}"
P=$(mktemp -d "${TMPDIR:-/tmp}/yu-lifetime.XXXXXXXX")
P=$(cd "$P" && pwd)
trap 'rm -r -- "$P"' EXIT
trap 'exit 1' HUP INT TERM
export CARGO_TARGET_DIR="$P/build" CARGO_BUILD_JOBS=6 RUST_MIN_STACK=33554432 LC_ALL=C.UTF-8
export YUAMI_CACHE=off YULANG_CACHE=off YUAMI_WORKLOAD="$P/inputs"
unset YUAMI_STANDARD_HEADERS YU_READY_DETAIL YU_POLL YU_CUT YU_CUT_LOG YU_RETAIN YU_SIGNAL YU_BINDERS YU_ORIGIN YU_BOUNDARY YU_WITNESS YU_LIFETIME
ulimit -s 32768
ulimit -c 0
N=notes/verification
T=$N/2027-01-02-inference-retain
B=$N/2027-01-02-inference-prefix
H=$N/2027-01-02-inference-binders
A=$N/2027-01-02-inference-boundary
rev=4802465acda5a319f9d7938be6a167bd31eee31d
for file in "$dir"/*.sh; do bash -n "$file"; done
rustfmt --edition 2024 --check "$dir"/*.rs
mode=${1:-verify}
mkdir "$P"/{src,trace,bench}
if [[ $mode == run ]]; then
    for copy in src trace; do git archive "$rev" | tar xf - -C "$P/$copy"; done
    cd "$P/src"
elif [[ $mode == verify ]]; then
    git archive "$rev" crates/yu-core/src | tar xf - -C "$P/trace"
else
    exit 2
fi
python3 -B "$B/install.py" "$P/trace"
python3 -B "$T/profile.py" "$P/trace"
python3 -B "$T/compact.py" "$P/trace"
python3 -B "$H/install.py" "$P/trace"
python3 -B "$A/install.py" "$P/trace"
python3 -B "$H/detail.py" "$P/trace"
python3 -B "$dir/install.py" "$P/trace"
python3 -B "$N/2026-12-31-main-inference/programs.py" "$P/inputs"
cp "$N/2026-12-31-propagation/compare.py" "$P/bench/"
python3 -B "$N/2027-01-02-inference-ready/worker.py" | python3 -B "$B/compare.py" flatten >"$P/bench/probe.rs"
if [[ $mode == verify ]]; then
    mkdir "$P/meter"
    python3 -B "$N/2027-01-01-inference-reuse/allocation.py" "$P"
    python3 -B "$dir/workers.py" "$P"
    cp "$dir"/{time,times,holes,memory,watch,control,threads}.csv "$dir/checks.txt" "$P/"
    python3 -B "$dir/stats.py" "$P"
    python3 -B "$dir/chart.py" "$P"
    cmp "$dir/profile.svg" "$P/profile.svg"
    for f in phases groups summary outcomes slices; do cmp "$dir/$f.csv" "$P/$f.csv"; done
    exit 0
fi
for name in base test; do
    if [[ $name == test ]]; then cd "$P/trace"; fi
    timeout 780 cargo build --release --locked -j6 -p yu-core --lib --features syntax
    python3 -B "$P/bench/compare.py" --link "$P/build/release" "$P/bench/$name"
    YU_BOUNDARY=split YU_BINDERS=extend YU_CUT=delta timeout 120 "$P/bench/$name" --check > "$P/$name.check"
    if [[ $name == base ]]; then bash "$dir/control.sh" "$P"; fi
done
cd "$P/src"
bash "$dir/link.sh" "$P"
bash "$dir/measure.sh" "$P"
python3 -B "$dir/stats.py" "$P"
python3 -B "$dir/chart.py" "$P"
cat "$P"/{summary,phases,watch}.csv
if [[ -n ${OUTPUT_DIR:-} ]]; then
    mkdir "$OUTPUT_DIR"
    cp "$P"/*.csv "$P/checks.txt" "$P/profile.svg" "$OUTPUT_DIR/"
fi
