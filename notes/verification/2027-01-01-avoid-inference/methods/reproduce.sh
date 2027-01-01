#!/usr/bin/env bash
# Run from the repository root with a fresh output directory.
set -euo pipefail
runner=$(cd "$(dirname "$0")" && pwd)
control=e83c755044a1d89f93264147038804fa4dfa1d72
final=d08a775daba0244bf4ff57d3bd574b4bd53940e9
out=${1:?supply an output directory}
tmp=$(mktemp -d /tmp/yu-methods-XXXXXXXX)
trap 'rm -r -- "$tmp"' EXIT
bash "$runner/extract.sh" "$tmp" control "$control"
bash "$runner/extract.sh" "$tmp" final "$final"
python3 -B "$runner/summarize.py" "$tmp" "$out"
