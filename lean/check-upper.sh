#!/bin/sh
# Check both generated modules, all u8 meets, and actual propagation
# traces, including known-inconsistent calls and altered evidence.
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
lake build --wfail Yulang.UpperReplay
lake env lean --trust=0 --run RunRustUpper.lean
file="$out/Upper.lean"
YULANG_UPPER_REPORT="$file" \
  cargo test --config profile.test.package.yu-syntax.opt-level=1 --locked -p yu-core \
    --features syntax --lib -- check_upper_
test "$(grep -c ' = false := by decide +kernel' "$file")" -eq 8
test "$(grep -c ' = true := by decide +kernel' "$file")" -gt 2
test "$(grep -c '⟩ true = true := by decide +kernel' "$file")" -gt 2
LEAN_NUM_THREADS=2 lake env lean --trust=0 -DwarningAsError=true "$file"
echo "PASS upper bounds $(grep -c ' = true := by decide +kernel' "$file") distinct, 8 altered"
echo "Structural lower masks $(grep -c '⟩ true = true ' "$file"), extended masks $(grep -c '⟩ false = true ' "$file")"
