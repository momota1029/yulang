#!/usr/bin/env bash
set -euo pipefail
out=$(realpath "$1")
v=notes/verification
sed -n '/^out=/,/^before, after = read("before")/{ /^before, after = read("before")/!p; }
    /^for r in read("records"):/,/^for case in ("effects", "moments", "fit"):/{ /^for case in ("effects", "moments", "fit"):/!p; }
    $aPY' "$v/2027-01-02-integer-operands/check.sh" | bash -s -- "$out"
python3 -B - "$out" <<'PY'
import csv
from pathlib import Path
import sys

root = Path(sys.argv[1])
def read(name):
    with (root / (name + ".csv")).open() as f:
        return list(csv.DictReader(f))

for r in read("counts"):
    if r["group"]=="total":
        assert int(r["Ir"]) == sum(int(c["self_Ir"]) for c in read("costs")
                                   if c["case"]==r["case"] and c["version"]==r["version"])
for first in ("before", "after"):
    seq=read("from-"+first)
    for case in ("math","paper"):
        for v in ("before","after"):
            assert [int(r["trial"]) for r in seq if r["case"]==case and r["version"]==v]==list(range(129))
PY
sed '/^for tag in ("before", "after"):/,/^$/d
    s/, "run_session"//
    s/, "extended", "pilot", "long"/, "pilot"/
    s/, "prose-before", "prose-after"//
    s/math=42, paper=42/math=8, paper=8/
    s/math=54, paper=54/math=18, paper=18/
' "$v/2027-01-02-print-transfers/report.py" | python3 -B - "$@"
