#!/usr/bin/env bash
set -euo pipefail
out=$(realpath "$1")
python3 -B - "$out" <<'PY'
import csv
from pathlib import Path
import sys

root = Path(sys.argv[1])
def read(name):
    with (root / (name + ".csv")).open() as f:
        return list(csv.DictReader(f))

data = read("paths")
assert len(data) == 5 and {r["case"] for r in data} == {"math", "paper", "fit", "rows", "tiers"}
# In the second variant the first assignment is an ordinary dispatch.
offset = int(any(r["symbol"]=="follow_chain" and int(r["calls"]) for r in read("costs")))
for row in data:
    n = {k:int(x) for k,x in row.items() if k!="case" and not k.endswith("sha256")}
    assert n["writes"] == (2-offset)*n["taken2"] + (3-offset)*n["taken3"]
    assert n["taken2"] <= n["visits2"] and n["taken3"] <= n["visits3"]
    assert n["dispatch"] - n["remaining"] == n["writes"] - n["head"] - n["end"]
    if offset:
        assert n["head"] == n["end"] == 0
    print(row["case"], n["writes"], f"{100*(1-n['remaining']/n['dispatch']):.3f}%")
for r in read("counts"):
    if r["group"] == "total":
        assert int(r["Ir"]) == sum(int(c["self_Ir"]) for c in read("costs")
                                   if c["case"] == r["case"] and c["version"] == r["version"])
for first in ("before","after"):
    seq=read("from-"+first)
    for case in ("math","paper"):
        for v in ("before","after"):
            assert [int(r["trial"]) for r in seq if r["case"]==case and r["version"]==v]==list(range(129))
PY
v=notes/verification
sed '/^before, after = read("before")/,/^for r in read("records"):/{
    /^for r in read("records"):/!d
}
/^pdf, = /,$d' "$v/2027-01-02-integer-operands/check.sh" | sed '$aPY' | bash -s -- "$@"
sed '/^for tag in ("before", "after"):/,/^$/d
    s/, "run_session"//
    s/, "long"//
    s/, "prose-before", "prose-after"//
    s/math=42, paper=42/math=20, paper=20/
    s/math=54, paper=54/math=32, paper=32/
' "$v/2027-01-02-print-transfers/report.py" | python3 -B - "$@"
