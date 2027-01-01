#!/usr/bin/env bash
set -euo pipefail
here=$(realpath "$(dirname "$0")")
prev=$here/../2027-01-01-vm-paths
place=$here/../2027-01-01-vm-placement
d=$(realpath "$1")
out=$(realpath "$2")
shift 2
for cpu; do
    pair=$(mktemp -d "$d/launch.XXXXXXXX")
    ln -s "$d/after/yuami" "$pair/yuami"
    ln -s "$d/normal/yuami" "$pair/yuami-graph"
    bash "$place/cli.sh" "$d" "$out/timing/plain-base-$cpu" "$cpu" "${pair##*/}" graph
done
python3 -B "$prev/results.py" "$out" >"$out/results.tsv"
