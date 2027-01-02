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
assert len(data)==5 and {r["case"] for r in data}=={"math","paper","fit","rows","tiers"}
for r in data:
    same=sum(int(x["count"]) for x in read("guards") if x["test"]=="same" and x["case"]==r["case"])
    assert int(r["guards"]) == sum(int(x["count"]) for x in read("guards") if x["case"] == r["case"])
    n=int(r["false"])+int(r["true"])
    assert same == n + int(r["cell"]) + int(r["literal"]) + int(r["cold"])
    assert int(r["forwarded"])==n==int(r["dispatch"])-int(r["remaining"])
    print(r["case"],n,f"{100*n/int(r['dispatch']):.2f}%")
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
if [[ $# == 2 ]];then
    for v in before after;do
        cmp "$2/locality-$v/out.pdf" "$2/cg-$v-math/out.pdf"
    done
fi
