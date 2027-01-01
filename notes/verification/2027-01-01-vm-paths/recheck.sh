#!/usr/bin/env bash
# Repeat with the same binaries and inputs. Reverse the link order on the other CPU.
set -euo pipefail
here=$(realpath "$(dirname "$0")")
place=$here/../2027-01-01-vm-placement
d=$(realpath "$1")
out=$2
cpu=$3
shift 3
mkdir -p "$out/timing"
for link; do
    {
        date -u
        cat /proc/loadavg
        if [[ -r /proc/pressure/cpu ]]; then cat /proc/pressure/cpu; fi
    } >>"$out/load-$cpu.txt"
    bash "$place/cli.sh" "$d" "$out/timing/plain-$link-$cpu" "$cpu" "compare-$link" new
done
python3 -B "$here/results.py" "$out" >"$out/results.tsv"
