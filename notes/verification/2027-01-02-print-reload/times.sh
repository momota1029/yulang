#!/usr/bin/env bash
set -euo pipefail
here=$(realpath "$(dirname "$0")")
d=$(realpath "$1")
out=$(realpath "$2")
measure=notes/verification/2027-01-02-bundled-print/measure.py
sed 's/for trial in range(6):/for trial in range(8):/' "$measure" |
    timeout 120 python3 -B - "$d" time repeat > "$out/wall.csv"
timeout 130 python3 -B "$here/intervals.py" "$d" > "$out/intervals.csv"
python3 -B "$here/report.py" "$out"
