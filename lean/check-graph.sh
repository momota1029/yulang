#!/bin/sh
# Verify the generated passes, then read every result from the compiled resolver.
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
lake build --wfail Yulang.MethodReplay Yulang.SequenceProbe
lake env lean --trust=0 --run RunRustGraph.lean
file="$out/Graph.lean"
sequences="$out/Sequences.lean"
YULANG_SEQUENCE_REPORT="$sequences" YULANG_GRAPH_REPORT="$file" \
  cargo test --config profile.test.package.yu-syntax.opt-level=1 --locked -p yu-core \
    --features syntax --lib -- recursive::graph check_sequence_views
test "$(grep -c '^example : Partition.Replay.check .* = true := by decide +kernel' "$file")" -eq 7
test "$(grep -c '^example : MethodWave.Replay.check .* = true := by decide +kernel' "$file")" -eq 2
test "$(grep -c ' = false := by decide +kernel' "$file")" -eq 10
LEAN_NUM_THREADS=2 lake env lean --trust=0 -DwarningAsError=true "$file"
echo "PASS 7 partitions, 2 method updates, 10 altered measurements"
test "$(grep -c '^example : check .* = true := by decide +kernel' "$sequences")" -gt 0
test "$(grep -c '^example : check .* = false := by decide +kernel' "$sequences")" -eq 3
LEAN_NUM_THREADS=2 lake env lean --trust=0 -DwarningAsError=true "$sequences"
echo "PASS $(grep -c ' = true := by decide +kernel' "$sequences") sequence reports and 3 altered reports"
