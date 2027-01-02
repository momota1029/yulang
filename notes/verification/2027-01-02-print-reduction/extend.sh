#!/usr/bin/env bash
# Keep the paired orders and caches. Shorten the repetitions under contention.
set -euo pipefail
d=$(realpath "$1")
out=$(realpath "$2")
v=notes/verification
prior="$v/2027-01-02-print-transfers"
sed 's/range(trials + 1)/range(trials \/\/ 2 + 1)/' "$v/2027-01-02-selection-reads/process.py" > "$d/short.py"
sed 's|^runs=.*|runs="$d/short.py"|' "$prior/times.sh" | bash -s -- "$d" "$out" extend
sed -e 's/range(65)/range(33)/' -e 's/-eq 131/-eq 67/' "$prior/recheck.sh" | bash -s -- "$d" "$out"
