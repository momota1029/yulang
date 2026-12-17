#!/bin/sh
# Check generated instructions and compare physical output bits to the grid.
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
lake build --wfail Yulang.Binary64Replay Yulang.RustBinary64
lake env lean --trust=0 --run RunRustBinary64.lean
YULANG_BINARY64_REPORT="$out/Cast.lean" \
  cargo test --config profile.test.package.yu-syntax.opt-level=1 --locked -p yu-core \
    --features syntax --lib -- interval::rational::checks
test -s "$out/Cast.lean"
LEAN_NUM_THREADS=2 lake env lean --trust=0 -DwarningAsError=true "$out/Cast.lean"
positive=$(grep -c '= true := by decide +kernel' "$out/Cast.lean")
negative=$(grep -c '= false := by decide +kernel' "$out/Cast.lean")
test "$positive" -eq "$negative"
echo "PASS $positive binary64 observations, $negative alterations rejected"
