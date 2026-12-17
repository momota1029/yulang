#!/bin/sh
# Compare each resolved term to its solved graphs and public scheme.
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
lake build --wfail Yulang.StructuralSourcePhysical
file="$out/Source.lean"
YULANG_SOURCE_REPORT="$file" \
  cargo test --config profile.test.package.yu-syntax.opt-level=1 --locked -p yu-core \
    --features syntax --lib -- check_structural_source
verified=$(grep -c ' = true := by decide +kernel' "$file")
damaged=$(grep -c ' = false := by decide +kernel' "$file")
test "$verified" -eq 15
test "$damaged" -eq 14
test "$(grep -c '\.certified l r cut ' "$file")" -eq "$verified"
test "$(grep -c '^private theorem maximal' "$file")" -eq "$verified"
test "$(grep -c '^example : direct d' "$file")" -eq "$verified"
test "$(grep -c '^example : exactTags d' "$file")" -eq 14
test "$(grep -c '^example : ¬ exactTags d1 ' "$file")" -eq 1
test "$(grep -c '∧ ¬ maximal ' "$file")" -eq 4
test "$(grep -c '^example : ¬ direct ' "$file")" -eq 3
test "$(grep -c '^example : Question.answer ' "$file")" -eq 4
test "$(grep -c '^example : ¬ Question.answer ' "$file")" -eq 5
test "$(grep -c '\.observe ' "$file")" -eq 5
test "$(grep -c '^example : .*r1\.fits ' "$file")" -eq 4
test "$(grep -c '^private theorem code' "$file")" -eq "$verified"
test "$(grep -c '^example : Reading.decode' "$file")" -eq "$verified"
test "$(grep -c '\.sound ops' "$file")" -eq "$verified"
test "$(grep -c '^example : ¬ .*\.checkCode ' "$file")" -eq 10
test "$(grep -c 'Bytecode.drive ' "$file")" -eq 3
test "$(grep -c '^private theorem matched' "$file")" -eq "$verified"
test "$(grep -c '^example : ¬ .*\.checkEvents ' "$file")" -eq 9
test "$(grep -c '^private theorem atlas' "$file")" -eq "$verified"
test "$(grep -c '^example := r.*\.inspectLog ' "$file")" -eq "$((2*verified))"
test "$(grep -c '^example : ¬ Bytecode.Replay.check' "$file")" -eq "$((4*verified))"
LEAN_NUM_THREADS=2 lake env lean --trust=0 -DwarningAsError=true "$file"
echo "PASS $verified resolved definitions, $damaged altered measurements"
echo "PASS input maximality, raw tags, 7 altered constraints and 9 public queries"
echo "PASS $verified Certified contracts, 5 concrete image observations and 4 argument checks"
echo "PASS $verified measured bytecode programs, 3 addressed runs and 10 altered arrays"
echo "PASS $verified solver event streams and 9 altered resolution records"
echo "PASS $((2*verified)) scheduled machine runs and $((4*verified)) altered read counts or pulses"
