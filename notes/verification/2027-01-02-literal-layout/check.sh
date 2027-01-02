#!/usr/bin/env bash
# Run at the repository root, optionally with the original benchmark directory.
set -euo pipefail
out=$(realpath "$1")
python3 -B - "$out" <<'PY'
import csv
from pathlib import Path
import sys


def reads(name):
    with (Path(sys.argv[1]) / (name + ".csv")).open() as stream:
        return {(r["input"],r["type"]): r for r in csv.DictReader(stream)}


a, b = reads("before"), reads("after")
assert a.keys() == b.keys()
for k, x in a.items():
    y = b[k]
    n = sum(int(x[tag] or 0) for tag in ("0-4", "5-8", "9-12", "13-14"))
    assert int(x["reads"]) - int(y["reads"]) == n
    assert x["15+"] == y["15+"]
    assert int(y["eq_cell_text"] or 0) == int(x["15+"] or 0)
    if k[1] == "all":
        print(k[0], x["reads"], y["reads"], n, "inlined")
PY
# The earlier transfer counters are outside this experiment.
sed '/^for tag in ("before", "after"):/,/^$/d' notes/verification/2027-01-02-print-transfers/report.py |
    python3 -B - "$@"
python3 -B - "$out" <<'PY'
import csv
from pathlib import Path
from statistics import median
import sys

with (Path(sys.argv[1]) / "labels.csv").open() as f:
    lines = list(csv.DictReader(f))
assert len(lines) == 4 * 33 and all(int(r["total"]) == 28672 for r in lines)
paired = []
for key in ["before", "after", "python", "node"]:
    group = [r for r in lines if r["version"] == key]
    assert [int(r["trial"]) for r in group] == list(range(33))
    vs = [int(r["ns"])/1e6 for r in group[1:]]
    print(key, group[0]["engine"], median(vs), min(vs), max(vs))
    paired.append(vs)
rates = [100*(1-y/x) for x, y in zip(paired[0], paired[1], strict=True)]
print("label savings (%)", median(rates), sum(x > 0 for x in rates))
PY
