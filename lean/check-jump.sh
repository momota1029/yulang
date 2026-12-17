#!/bin/sh
# Check the generated index, actual control and relocation records,
# and deliberate alterations of independent fields of those records.
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
lake build --wfail Yulang.JumpRust Yulang.JumpContract
lake env lean --trust=0 --run RunRustJump.lean
file="$out/Jump.lean"
script="$out/Scalar.lean"
YULANG_JUMP_REPORT="$file" YULANG_JUMP_SCRIPT="$script" \
  cargo test --config profile.test.package.yu-syntax.opt-level=1 \
  --locked -p yu-core --features syntax --lib -- check_jump_
test "$(grep -c ' = true := by decide +kernel' "$file")" -eq 12
test "$(grep -c ' = false := by decide +kernel' "$file")" -eq 8
LEAN_NUM_THREADS=2 lake env lean --trust=0 -DwarningAsError=true "$file"
echo 'PASS jump index, 8 tapes, 4 rejected branches, 8 altered observations'
test "$(grep -c '^example := @all_inputs ' "$script")" -eq 9
test "$(grep -c '^example := Typing.public_safe' "$script")" -eq 9
test "$(grep -c '^example := @observed ' "$script")" -ge 9
test "$(grep -c '^example := Typing.initializer_safe' "$script")" -eq "$(grep -c '^example := @observed ' "$script")"
test "$(grep -c ' = false := by decide +kernel' "$script")" -eq 16
LEAN_NUM_THREADS=2 lake env lean --trust=0 -DwarningAsError=true "$script"
echo "PASS 9 scalar images with checked public signatures, $(grep -c '^example := @observed ' "$script") typed evaluations, 16 alterations rejected"
