#!/usr/bin/env bash
# Usage: LEAN_PATH=focused-build bash replay.sh /path/to/lean
set -euo pipefail
here=$(cd "$(dirname "$0")"; pwd)
lean=$(realpath "$1")
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
python3 "$here/generate.py" "$dir/raw.json" > "$dir/reference.txt"
cmp "$dir/reference.txt" "$here/reference.txt"
cp "$here/RunRawOracle.lean.txt" "$dir/RunRawOracle.lean"
"$lean" -j 1 --trust=0 -DwarningAsError=true --run "$dir/RunRawOracle.lean" "$dir/raw.json" > "$dir/results.txt"
cmp "$dir/results.txt" "$here/results.txt"
cat "$dir/reference.txt" "$dir/results.txt"
