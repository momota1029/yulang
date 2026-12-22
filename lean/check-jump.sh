#!/bin/sh
# Check the generated index, actual control and relocation records,
# and deliberate alterations of independent fields of those records.
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
lake build --wfail Yulang.JumpRust Yulang.JumpExprInput Yulang.StrictExitPrefix
lake env lean --trust=0 --run RunRustJump.lean
file="$out/Jump.lean"
script="$out/Scalar.lean"
strict_exit="$out/StrictExit.lean"
YULANG_JUMP_REPORT="$file" YULANG_JUMP_SCRIPT="$script" \
YULANG_STRICT_EXIT_REPORT="$strict_exit" \
  cargo test --config profile.test.package.yu-syntax.opt-level=1 \
  --locked -p yu-core --features syntax --lib -- check_jump_ check_strict_exit_replay
test "$(grep -c ' = true := by decide +kernel' "$file")" -eq 12
test "$(grep -c ' = false := by decide +kernel' "$file")" -eq 8
LEAN_NUM_THREADS=2 lake env lean --trust=0 -DwarningAsError=true "$file"
echo 'PASS jump index, 8 tapes, 4 rejected branches, 8 altered observations'
test "$(grep -c '^example := @all_inputs ' "$script")" -eq 15
test "$(grep -c '^example := Typing.public_safe' "$script")" -eq 15
test "$(grep -c '^example := @observed ' "$script")" -ge 47
test "$(grep -c '^example := Typing.initializer_safe' "$script")" -eq "$(grep -c '^example := @observed ' "$script")"
test "$(grep -c '^example := Script.script ' "$script")" -eq 15
test "$(grep -c '^example := Script.finished ' "$script")" -eq 14
test "$(grep -c '^example := @Script.observed ' "$script")" -eq 15
test "$(grep -c '^example : Script.forward .* = false' "$script")" -eq 1
test "$(grep -c '^example := Expr.public_inputs ' "$script")" -eq 15
test "$(grep -c '^example := Expr.selection.mp ' "$script")" -eq 15
test "$(grep -c '^example := Expr.script ' "$script")" -eq 15
test "$(grep -c '^example := @Expr.observed ' "$script")" -eq 15
test "$(grep -c '^example : Expr.verify ' "$script")" -eq 14
test "$(grep -c ' = false := by decide +kernel' "$script")" -eq 38
LEAN_NUM_THREADS=2 lake env lean --trust=0 -DwarningAsError=true "$script"
echo "PASS 15 scalar images with checked resolved expressions, initialization, control flow and public signatures, $(grep -c '^example := @observed ' "$script") typed evaluations, 37 alterations rejected"
test "$(grep -c ' = true := by decide +kernel' "$strict_exit")" -ge 4
test "$(grep -c ' = false := by decide +kernel' "$strict_exit")" -ge 4
test "$(grep -c '^example : Cut.check .* = true := by decide +kernel' "$strict_exit")" -eq 17
test "$(grep -c '^example : Cut.check .* = false := by decide +kernel' "$strict_exit")" -ge 10
test "$(grep -c '^example : check .*\.listSelectBatch .* = true := by decide +kernel' "$strict_exit")" -ge 2
LEAN_NUM_THREADS=2 lake env lean --trust=0 -DwarningAsError=true "$strict_exit"
echo "PASS $(grep -c ' = true := by decide +kernel' "$strict_exit") lexical exit prefixes, $(grep -c ' = false := by decide +kernel' "$strict_exit") alterations rejected"
echo "Including exhaustive lexical exits from conditionals, scalar, fixed-tuple, closed-record, list and guarded Boolean cases; uncast list snapshots, scalar packs, nested array row columns, and concrete list selections and batches"
