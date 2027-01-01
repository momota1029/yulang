#!/usr/bin/env bash
# Repeat the ordinary build's daily controls sequentially after the main comparison.
set -euo pipefail
work=$(realpath "$1")
out=$(realpath "$2")
pair=$(mktemp -d "$work/repeat.XXXXXXXX")
trap 'rm -r -- "$pair"' EXIT
trap 'exit 1' HUP INT TERM
ln -s "$work/after/run-base" "$pair/run-base"
ln -s "$work/normal/run-base" "$pair/run-jit"
ln -s "$work/inputs/control" "$pair/control"
export FORWARD_NOTES=$(realpath "$(dirname "$0")/..")
mkdir "$out/control"
for cpu in "$3" "$4"; do
    dest=$out/control/plain-$cpu
    /usr/bin/time -a -o "$out/control/meter.tsv" -f "$cpu\t%e\t%x" \
        timeout 60 taskset -c "$cpu" python3 -B "$work/measure.py" "$pair" daily > "$dest.csv"
    python3 -B "$work/measure.py" "$dest.csv" > "$dest.txt"
done
