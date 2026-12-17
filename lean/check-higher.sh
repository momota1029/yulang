#!/bin/sh
# Rebuild higher-order inputs from their producing instructions. The
# caller's trace and the consumer trace are both checked by the kernel.
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
lake build --wfail Yulang.WindowByteCallProof
file="$out/Higher.lean"
YULANG_HIGHER_REPORT="$file" \
  cargo test --config profile.test.package.yu-syntax.opt-level=1 --locked -p yu-core \
    --features syntax --lib -- effect::bytecode::higher::compare_constructed_inputs --exact
expected=32
test "$(grep -c '^private theorem trace' "$file")" -eq "$expected"
test "$(grep -c '^example := (Higher.certified ' "$file")" -eq "$expected"
test "$(grep -c '^example := (Physical.Calls.certified ' "$file")" -eq "$expected"
for change in extraRead wrongFeed; do
  test "$(grep -c "^example : ¬ Higher.check .*(Higher.$change " "$file")" -eq "$expected"
done
test "$(grep -c '^example : .*\.providers = .*\.providers' "$file")" -eq 2
test "$(grep -c '^example : ¬ Higher.check .* log.*Other ' "$file")" -eq 2
LEAN_NUM_THREADS=2 lake env lean --trust=0 -DwarningAsError=true "$file"
echo "PASS $expected higher-order schedules at native index width, $((2*expected)) altered reports, 2 indistinguishable tags with distinct calls"
