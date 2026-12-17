#!/bin/sh
# Replay actual initializer syntax, observed closures and projected role slots.
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
lake build --wfail Yulang.StoredReplay
YULANG_STORED_REPORT="$out/Stored.lean" \
  cargo test --config profile.test.package.yu-syntax.opt-level=1 --locked -p yu-core \
    --features syntax --lib -- check_stored_dispatch
test -s "$out/Stored.lean"
LEAN_NUM_THREADS=2 lake env lean --trust=0 -DwarningAsError=true "$out/Stored.lean"
bindings=$(grep -c '^example : check .* = true := by decide +kernel' "$out/Stored.lean")
cuts=$(grep -c '^example : checkCut .* = true := by decide +kernel' "$out/Stored.lean")
opens=$(grep -c '^example : Projection.replay .* = true := by decide +kernel' "$out/Stored.lean")
choices=$(grep -c '^example : Projection.Selection.assess .* = true := by decide +kernel' "$out/Stored.lean")
witnesses=$(grep -c '^example : Projection.diagonal .* = true := by decide +kernel' "$out/Stored.lean")
altered=$(grep -c '= false := by decide +kernel' "$out/Stored.lean")
echo "PASS $bindings stored values, $cuts binder partitions, $opens field openings, $choices component decisions, $witnesses diagonal substitutions, $altered alterations rejected"
