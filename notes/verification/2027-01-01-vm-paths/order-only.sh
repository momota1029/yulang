#!/usr/bin/env bash
set -euo pipefail
here=$(realpath "$(dirname "$0")")
place=$here/../2027-01-01-vm-placement
for cpu in "$3" "$4"; do
    bash "$place/pair.sh" "$1" "$2/timing/order-only-$cpu" "$cpu" normal/base normal/full first cold
done
python3 -B "$here/results.py" "$2" >"$2/results.tsv"
