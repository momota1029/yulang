#!/usr/bin/env bash
# Compare the shared write against the extra Step and Store changes.
set -euo pipefail
d=$(realpath "$1")
here=$(realpath "$(dirname "$0")")
root=$(mktemp -d "$d/ab.XXXXXXXX")
for pair in inputs:inputs before:latest after:normal latest:stepjit normal:stepplain; do
    ln -s "$d/${pair#*:}" "$root/${pair%:*}"
done
python3 -B "$here/size.py" "$root" >"$2/sizes.tsv"
bash "$here/compare.sh" "$root" "$2/timing" "$3"
python3 -B "$here/results.py" "$2" >"$2/results.tsv"
