#!/bin/sh
# Capture Table::build on the regression programs, then check every result
# and both deliberately altered measurements in the Lean kernel.
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
lake build --wfail Yulang.DispatchReplay
YULANG_DISPATCH_REPORT="$out/Dispatch.lean" \
  cargo test --config profile.test.package.yu-syntax.opt-level=1 --locked -p yu-core \
    --features syntax --lib -- check_dispatch_traces
test -s "$out/Dispatch.lean"
test "$(grep -c ' = false := by decide +kernel' "$out/Dispatch.lean")" -eq 2
LEAN_NUM_THREADS=2 lake env lean --trust=0 -DwarningAsError=true "$out/Dispatch.lean"
echo "PASS $(grep -c ' = true := by decide +kernel' "$out/Dispatch.lean") distinct dispatch tables and 2 altered measurements"
