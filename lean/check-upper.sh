#!/bin/sh
# Check generated upper and weak solvers, all u8 meets, and actual propagation
# traces, including known-inconsistent calls and altered evidence.
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
lake build --wfail Yulang.UpperPublication Yulang.RustWeak Yulang.RustExposure
lake env lean --trust=0 --run RunRustWeak.lean
lake env lean --trust=0 --run RunRustExposure.lean
lake env lean --trust=0 --run RunRustUpper.lean
file="$out/Upper.lean"
history="$out/History.lean"
weak="$out/Weak.lean"
sparse="$out/Sparse.lean"
YULANG_SPARSE_REPORT="$sparse" \
YULANG_WEAK_REPORT="$weak" YULANG_UPPER_REPORT="$file" YULANG_UPPER_HISTORY="$history" \
  cargo test --config profile.test.package.yu-syntax.opt-level=1 --locked -p yu-core \
    --features syntax --lib -- check_upper_ check_weak_displays check_sparse_interface
test "$(grep -c ' = false := by decide +kernel' "$file")" -eq 11
test "$(grep -c ' = true := by decide +kernel' "$file")" -gt 2
test "$(grep -c '⟩ true \[.*\] = true := by decide +kernel' "$file")" -gt 2
LEAN_NUM_THREADS=2 lake env lean --trust=0 -DwarningAsError=true "$file"
echo "PASS upper bounds $(grep -c ' = true := by decide +kernel' "$file") distinct, 11 altered"
echo "Structural lower masks $(grep -c '⟩ true \[.*\] = true ' "$file"), extended masks $(grep -c '⟩ false \[.*\] = true ' "$file")"
test "$(grep -c '^example : check .* = true := by decide +kernel' "$history")" -eq 7
test "$(grep -c '^example : checkWithWrites .* = true := by decide +kernel' "$history")" -eq 7
test "$(grep -c '^example : checkWithWrites .* = false := by decide +kernel' "$history")" -eq 1
test "$(grep -c '^example : checkOpen .* = true := by decide +kernel' "$history")" -eq 1
test "$(grep -c '^example : checkOpen .* = false := by decide +kernel' "$history")" -eq 6
test "$(grep -c ' = false := by decide +kernel' "$history")" -eq 15
test "$(grep -c '^example : checkpointWithWrites .* = true := by decide +kernel' "$history")" -gt 4
LEAN_NUM_THREADS=2 lake env lean --trust=0 -DwarningAsError=true "$history"
echo "PASS ordered checkpoints $(grep -c '^example : checkpointWithWrites .* = true ' "$history"), 7 public types with checked sweep observations, 9 altered histories, stores or projections"
echo "PASS two fresh openings of one scalar scheme, six altered openings rejected"
test "$(grep -c ' = true := by decide +kernel' "$weak")" -eq 17
test "$(grep -c ' = false := by decide +kernel' "$weak")" -eq 20
LEAN_NUM_THREADS=2 lake env lean --trust=0 -DwarningAsError=true "$weak"
echo "PASS 16 script runs, 1 cyclic layout and 20 altered weak records"
test "$(grep -c '^example : checkInputs .* = true := by decide +kernel' "$sparse")" -gt 0
test "$(grep -c '^example : check .* = true := by decide +kernel' "$sparse")" -gt 10
test "$(grep -c ' = false := by decide +kernel' "$sparse")" -eq 13
LEAN_NUM_THREADS=2 lake env lean --trust=0 -DwarningAsError=true "$sparse"
echo "PASS $(grep -c ' = true := by decide +kernel' "$sparse") signed interfaces and waiting sets, 13 alterations rejected"
