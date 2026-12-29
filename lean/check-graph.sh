#!/bin/sh
# Verify the generated passes, then read every result from the compiled resolver.
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
lake build --wfail Yulang.MethodReplay Yulang.SequenceProbe Yulang.SequenceSlots Yulang.FoldGraph Yulang.BranchInputs
lake env lean --trust=0 --run RunRustGraph.lean
file="$out/Graph.lean"
sequences="$out/Sequences.lean"
sources="$out/Sources.lean"
folds="$out/Folds.lean"
branches="$out/Branches.lean"
YULANG_BRANCH_REPORT="$branches" \
YULANG_FOLD_REPORT="$folds" \
YULANG_SEQUENCE_SOURCES="$sources" YULANG_SEQUENCE_REPORT="$sequences" YULANG_GRAPH_REPORT="$file" \
  cargo test --config profile.test.package.yu-syntax.opt-level=1 --locked -p yu-core \
    --features syntax --lib -- recursive::graph check_sequence_views check_sequence_sources check_fold_graphs check_branch_inputs
test "$(grep -c '^example : Partition.Replay.check .* = true := by decide +kernel' "$file")" -eq 7
test "$(grep -c '^example : MethodWave.Replay.check .* = true := by decide +kernel' "$file")" -eq 2
test "$(grep -c ' = false := by decide +kernel' "$file")" -eq 10
LEAN_NUM_THREADS=2 lake env lean --trust=0 -DwarningAsError=true "$file"
echo "PASS 7 partitions, 2 method updates, 10 altered measurements"
test "$(grep -c '^example : check .* = true := by decide +kernel' "$sequences")" -gt 0
test "$(grep -c '^example : check .* = false := by decide +kernel' "$sequences")" -eq 3
LEAN_NUM_THREADS=2 lake env lean --trust=0 -DwarningAsError=true "$sequences"
echo "PASS $(grep -c ' = true := by decide +kernel' "$sequences") sequence reports and 3 altered reports"
test "$(grep -c '^example : check .* = true := by decide +kernel' "$sources")" -gt 0
test "$(grep -c '^example : check .* = false := by decide +kernel' "$sources")" -eq 2
test "$(grep -c '^example : Yulang.SequenceSlots.check .* = true := by decide +kernel' "$sources")" -gt 0
test "$(grep -c '^example : Yulang.SequenceSlots.check .* = false := by decide +kernel' "$sources")" -eq 3
LEAN_NUM_THREADS=2 lake env lean --trust=0 -DwarningAsError=true "$sources"
echo "PASS $(grep -c ' = true := by decide +kernel' "$sources") source and slot reports and 5 altered reports"
test "$(grep -c '^example : check .* = true := by decide +kernel' "$folds")" -gt 0
test "$(grep -c '^example : check .* = false := by decide +kernel' "$folds")" -eq 7
LEAN_NUM_THREADS=2 lake env lean --trust=0 -DwarningAsError=true "$folds"
echo "PASS $(grep -c ' = true := by decide +kernel' "$folds") fold reports and 7 altered reports"
test "$(grep -c '^example : check .* = true := by decide +kernel' "$branches")" -gt 0
test "$(grep -c '^example : check .* = false := by decide +kernel' "$branches")" -eq 5
LEAN_NUM_THREADS=2 lake env lean --trust=0 -DwarningAsError=true "$branches"
echo "PASS $(grep -c ' = true := by decide +kernel' "$branches") branch reports and 5 altered reports"
