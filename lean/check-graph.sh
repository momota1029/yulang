#!/bin/sh
# Verify the generated passes, then read every result from the compiled resolver.
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
lake build --wfail Yulang.MethodReplay
lake env lean --trust=0 --run RunRustGraph.lean
file="$out/Graph.lean"
YULANG_GRAPH_REPORT="$file" \
  cargo test --config profile.test.package.yu-syntax.opt-level=1 --locked -p yu-core \
    --features syntax --lib -- recursive::graph
test "$(grep -c '^example : Partition.Replay.check .* = true := by decide +kernel' "$file")" -eq 7
test "$(grep -c '^example : MethodWave.Replay.check .* = true := by decide +kernel' "$file")" -eq 2
test "$(grep -c ' = false := by decide +kernel' "$file")" -eq 10
LEAN_NUM_THREADS=2 lake env lean --trust=0 -DwarningAsError=true "$file"
echo "PASS 7 partitions, 2 method updates, 10 altered measurements"
