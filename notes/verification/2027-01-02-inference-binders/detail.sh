#!/usr/bin/env bash
set -euo pipefail
dir=$(cd "$(dirname "$0")" && pwd)
cd "$(git -C "$dir" rev-parse --show-toplevel)"
rev=29fc8c35ff3999f1de2f5be35070005ebc530d30
df -h "${TMPDIR:-/tmp}"
P=$(mktemp -d "${TMPDIR:-/tmp}/yu-bind-check.XXXXXXXX")
P=$(cd "$P" && pwd)
trap 'rm -r -- "$P"' EXIT
trap 'exit 1' HUP INT TERM
export CARGO_TARGET_DIR="$P/build" CARGO_BUILD_JOBS=6 RUST_MIN_STACK=33554432 LC_ALL=C.UTF-8
export CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0 YUAMI_CACHE=off YULANG_CACHE=off YUAMI_WORKLOAD="$P/inputs"
unset YUAMI_STANDARD_HEADERS YU_READY_DETAIL YU_POLL YU_CUT YU_CUT_LOG YU_RETAIN YU_SIGNAL YU_BINDERS
ulimit -s 32768
ulimit -c 0
N=notes/verification
T=$N/2027-01-02-inference-retain
B=$N/2027-01-02-inference-prefix
mkdir "$P"/{trace,bench}
git archive "$rev" | tar xf - -C "$P/trace"
cd "$P/trace"
python3 -B "$B/install.py" "$P/trace"
python3 -B "$T/profile.py" "$P/trace"
python3 -B "$T/compact.py" "$P/trace"
python3 -B "$dir/install.py" "$P/trace"
python3 -B "$dir/detail.py" "$P/trace"
python3 -B "$N/2026-12-31-main-inference/programs.py" "$P/inputs"
cp "$N/2026-12-31-propagation/compare.py" "$P/bench/"
python3 -B "$N/2027-01-02-inference-ready/worker.py" >"$P/bench/probe.rs"
time timeout 780 cargo build --release --locked -j6 -p yu-core --lib --features syntax
python3 -B "$P/bench/compare.py" --link "$P/build/release" "$P/bench/test"
YU_CUT=audit YU_CUT_LOG=1 timeout 180 "$P/bench/test" --check >"$P/base.check" 2>"$P/audit.check.events" || { tail -10 "$P/audit.check.events" |cut -c1-150;exit 1; }
(cd "$P" && grep '  base.check$' "$dir/checks.txt" | sha256sum --check)
python3 -B "$dir/audit.py" "$P"
python3 -B "$dir/maps.py" "$P"
cat "$P/detail.csv"
