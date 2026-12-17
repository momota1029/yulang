#!/bin/sh
# Compare each resolved term to its solved graphs and public scheme.
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
lake build --wfail Yulang.StructuralSourceReplay
file="$out/Source.lean"
YULANG_SOURCE_REPORT="$file" \
  cargo test --config profile.test.package.yu-syntax.opt-level=1 --locked -p yu-core \
    --features syntax --lib -- check_structural_source
verified=$(grep -c ' = true := by decide +kernel' "$file")
damaged=$(grep -c ' = false := by decide +kernel' "$file")
test "$verified" -eq 12
test "$damaged" -eq 14
LEAN_NUM_THREADS=2 lake env lean --trust=0 -DwarningAsError=true "$file"
echo "PASS $verified resolved definitions, $damaged altered measurements"
