#!/bin/sh
# Check the generated index, actual control and relocation records,
# and deliberate alterations of independent fields of those records.
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
lake build --wfail Yulang.JumpRust
lake env lean --trust=0 --run RunRustJump.lean
file="$out/Jump.lean"
YULANG_JUMP_REPORT="$file" cargo test --config profile.test.package.yu-syntax.opt-level=1 \
  --locked -p yu-core --features syntax --lib -- check_jump_
test "$(grep -c ' = true := by decide +kernel' "$file")" -eq 12
test "$(grep -c ' = false := by decide +kernel' "$file")" -eq 8
LEAN_NUM_THREADS=2 lake env lean --trust=0 -DwarningAsError=true "$file"
echo 'PASS jump index, 8 tapes, 4 rejected branches, 8 altered observations'
