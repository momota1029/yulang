#!/usr/bin/env bash
# Compare the prepared 32-equation and 163-paragraph documents in both launch orders.
set -euo pipefail
d=$(realpath "$1")
out=$(realpath "$2")
unset YUAMI_STANDARD_HEADERS YULANG_CACHE YUAMI_CACHE LONG_CASES YUMARK_FONTS YUMARK_BODY_FONTS
sed -e '/^    with ExitStack() as stack:/i\    if case not in ("math", "paper"): continue' \
    -e 's/range(trials + 1)/range(49)/' notes/verification/2027-01-02-selection-reads/process.py > "$d/brief.py"
for start in before after; do
    end=before
    if [[ $start == before ]]; then end=after; fi
    timeout 80 taskset -c "${CPU:-8}" python3 -B "$d/brief.py" "$d" "$start" "$end" > "$out/from-$start.csv"
    python3 -B notes/verification/2027-01-01-vm-literals/summary.py "$out/from-$start.csv"
done
