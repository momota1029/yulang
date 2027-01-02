#!/usr/bin/env bash
set -euo pipefail
dir=$(cd "$(dirname "$0")" && pwd)
cd "$(git -C "$dir" rev-parse --show-toplevel)"
rev=58671e5551f7a9fdca2951da0f72d1de92eb2518
df -h "${TMPDIR:-/tmp}"
P=$(mktemp -d "${TMPDIR:-/tmp}/yu-retain.XXXXXXXX")
trap 'rm -r -- "$P"' EXIT
trap 'exit 1' HUP INT TERM
P=$(cd "$P" && pwd)
export CARGO_TARGET_DIR="$P/build" CARGO_BUILD_JOBS=6 RUST_MIN_STACK=33554432 LC_ALL=C.UTF-8
export CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0 YUAMI_CACHE=off YULANG_CACHE=off YUAMI_WORKLOAD="$P/inputs"
unset YUAMI_STANDARD_HEADERS YU_READY_DETAIL YU_POLL YU_CUT YU_CUT_LOG YU_RETAIN
ulimit -s 32768
ulimit -c 0
N=notes/verification
B=$N/2027-01-02-inference-prefix
mkdir "$P"/{src,trace,bench}
for f in "$dir"/*.sh; do bash -n "$f"; done
(cd lean && lean --trust=0 -DwarningAsError=true "$dir/Retention.lean")
rustfmt --edition 2024 --check "$dir"/{tests,edges,owners,profile}.rs
rustc --edition 2024 --test -Dwarnings "$dir/tests.rs" -o "$P/tests"
"$P/tests"
mode=${1:-verify}
if [[ $mode == verify ]]; then
    git archive "$rev" crates/yu-core/src | tar xf - -C "$P/trace"
    python3 -B "$B/install.py" "$P/trace"
    python3 -B "$dir/profile.py" "$P/trace"
    python3 -B "$dir/compact.py" "$P/trace"
    cp "$dir"/{time,base-alloc,before-alloc,after-alloc,before-forward,before-reverse,after-forward,vertices,links}.csv "$P/"
    python3 -B "$dir/owners.py" "$P"
    python3 -B "$dir/stats.py" "$P"
    python3 -B "$dir/dependencies.py" "$P"
    for name in summary allocation release reach dependencies; do cmp "$P/$name.csv" "$dir/$name.csv"; done
    exit 0
fi
[[ $mode == run ]] || exit 2
git archive "$rev" | tar xf - -C "$P/src"
git archive "$rev" | tar xf - -C "$P/trace"
cd "$P/src"
python3 -B "$B/install.py" "$P/trace"
python3 -B "$dir/profile.py" "$P/trace"
python3 -B "$N/2026-12-31-main-inference/programs.py" "$P/inputs"
cp "$N/2026-12-31-propagation/compare.py" "$P/bench/"
python3 -B "$N/2027-01-02-inference-ready/worker.py" >"$P/bench/probe.rs"
for binary in base before after; do
    if [[ $binary == after ]]; then python3 -B "$dir/compact.py" "$P/trace"; fi
    if [[ $binary == base ]]; then cd "$P/src"; else cd "$P/trace"; fi
    timeout 780 cargo build --release --locked -j6 -p yu-core --lib --features syntax
    python3 -B "$P/bench/compare.py" --link "$P/build/release" "$P/bench/$binary"
    YU_CUT=delta timeout 120 "$P/bench/$binary" --check >"$P/$binary.check"
    if [[ $binary != base ]]; then
        cmp "$P/base.check" "$P/$binary.check"
        bash "$dir/link.sh" "$P" "$binary"
        bash "$dir/diagnose.sh" "$P" "$binary"
    fi
done
cd "$P/src"
bash "$dir/check.sh" "$P"
python3 -B "$dir/owners.py" "$P"
python3 -B "$dir/dependencies.py" "$P"
bash "$dir/measure.sh" "$P"
cat "$P"/{reach,dependencies,release,allocation,summary}.csv
