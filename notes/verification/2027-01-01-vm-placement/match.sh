#!/usr/bin/env bash
set -euo pipefail
here=$(realpath "$(dirname "$0")")
notes=$here/..
d=$(realpath "$1")
out=$2
cpu=$3
mkdir -p "$out"
for name in before after; do
    r=$d/$name
    bash "$notes/2026-12-31-first-vm/trace.sh" "$r" "$cpu" base >"$out/$name-base.tsv"
    python3 -B "$notes/2027-01-01-vm-entry/order.py" "$r" >"$r/training"
done
python3 -B "$here/pin.py" "$d"
for name in before after; do
    r=$d/$name
    bash "$here/link.sh" "$r" pin both -C "link-arg=-T$r/pin.ld"
    bash "$here/link.sh" "$r" split split
    bash "$notes/2026-12-31-first-vm/trace.sh" "$r" "$cpu" pin >"$out/$name-pin.tsv"
done
for name in base pin; do
    python3 -B "$here/pin.py" "$d" "$name" >"$out/pc-$name.tsv"
done
