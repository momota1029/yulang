#!/usr/bin/env bash
# From the repository root, pass a fresh output directory for the two CSVs.
set -euo pipefail
runner=$(cd "$(dirname "$0")" && pwd)
control=e5ae8a40dc53dc2f31499eee5054c62e7bb681b7
final=b005a5279f968edcddc16f1cc88123b892e2a9dd
out=${1:?supply an output directory}
tmp=$(mktemp -d /tmp/yu-entry-XXXXXXXX)
trap 'rm -r -- "$tmp"' EXIT
bash "$runner/extract.sh" "$tmp" control "$control"
bash "$runner/extract.sh" "$tmp" final "$final"
python3 -B "$runner/summarize.py" "$tmp" "$out"
