#!/bin/sh
# Verify the emitted decisions and replay complete reads from actual scripts.
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
lake build --wfail Yulang.OutputReplay Yulang.RustOutput Yulang.GroundedDispatch Yulang.PendingTuple Yulang.InitializerInputs Yulang.WeakKeys Yulang.WeakTail Yulang.DefaultTuple Yulang.WeakFields
lake env lean --trust=0 --run RunRustDefaultTuple.lean
lake env lean --trust=0 --run RunRustOutput.lean
YULANG_OUTPUT_REPORT="$out/Outputs.lean" \
  cargo test --config profile.test.package.yu-syntax.opt-level=1 --locked -p yu-core \
    --features syntax --lib -- check_output_reads
test -s "$out/Outputs.lean"
LEAN_NUM_THREADS=2 lake env lean --trust=0 -DwarningAsError=true "$out/Outputs.lean"
positive=$(grep -c '= true := by decide +kernel' "$out/Outputs.lean")
negative=$(grep -c '= false := by decide +kernel' "$out/Outputs.lean")
echo "PASS $positive associated output observations, $negative alterations rejected"
