#!/usr/bin/env bash
set -euo pipefail
here=$(realpath "$(dirname "$0")")
d=$(realpath "$1")
bash "$here/../2027-01-01-vm-entry/replay.sh" "$d/inputs" 6 10 inputs
for root in "$d"/{before,after,latest,normal}; do
    mkdir -p "$root/paths"
    ln -s "$d/inputs/paths" "$root/paths/cases"
    ln -s "$d/inputs/cases" "$root/cases"
done
