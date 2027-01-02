#!/usr/bin/env bash
# Run at the repository root. With a second argument also check the PDFs.
set -euo pipefail
out=$(realpath "$1")
python3 -B - "$out" <<'PYTHON'
from collections import Counter
from pathlib import Path
import csv
import sys

root = Path(sys.argv[1])


def read(name):
    with (root / (name + ".csv")).open() as f:
        return list(csv.DictReader(f))


for order in ("before","after"):
    series = read("long-" + order)
    assert len(series) == 132
    for case in ("equations","paragraphs"):
        for version in ("before","after"):
            obs = [r for r in series if r["case"] == case and r["version"] == version]
            assert [int(r["trial"]) for r in obs] == list(range(33))
            assert all(r["calls"] == "1" and r["engine"] == "writer" for r in obs)

data = read("runs")
assert {r["case"] for r in data} == {"math","paper","rows","fit","tiers"} and len(data) == 5
for r in data:
    name = r["case"]
    pcs = int(r["pcs"])
    pairs = [x for x in read("pairs") if x["case"] == name]
    assert sum(int(x["count"]) for x in pairs) == pcs
    assert sum(int(x["count"]) for x in read("triples") if x["case"] == name) == pcs-2
    same = Counter()
    for x in pairs:
        if x["edge"] == "adjacent" and x["op"] == x["next"]:
            same[x["op"]] += int(x["count"])
    assert same["List"] == int(r["fused_list"]) + int(r["skipped_selection"])
    assert same["Set"] == int(r["fused_set"])
    assert pcs-int(r["fused_list"])-int(r["fused_set"]) == int(r["dispatch"])
    print(name, pcs, r["dispatch"], f"{100*(1-int(r['dispatch'])/pcs):.2f}%")
PYTHON
# Reuse the input, timing and digest checks. The previous literal counts
# no longer apply. run_session was inlined only in the baseline.
sed '/^before, after = read("before")/,/^for r in read("records"):/{
    /^for r in read("records"):/!d
}
/^# Reuse the print/,$d' notes/verification/2027-01-02-integer-operands/check.sh | bash -s -- "$@"
sed '/^for tag in ("before", "after"):/,/^$/d
    s/, "run_session"//
    s/"prose-after")/"prose-after","long-before","long-after")/
    /if name.startswith("prose-"):/i\                if name.startswith("long-"): group="long-repeat"
    s|"access-\*/\*.pdf"|"access/*.pdf", "fused/*.pdf"|
' notes/verification/2027-01-02-print-transfers/report.py | python3 -B - "$@"
python3 -B notes/verification/2027-01-02-print-reduction/repeat.py "$out"
python3 -B - "$@" <<'PY'
import csv
from hashlib import sha256
from pathlib import Path
import sys

root = Path(sys.argv[1])
with (root / "wall.csv").open() as f:
    hashes = {r["case"]: r["pdf_sha256"] for r in csv.DictReader(f) if r["version"] == "before"}
if len(sys.argv) == 3:
    d = Path(sys.argv[2])
    for case in ("math", "paper"):
        for version in ("before", "after"):
            paths = [d / f"paired-{version}-{case}-{i}/article.pdf" for i in range(6)]
            paths.append(d / f"dispatch-{version}-{case}/out.pdf")
            if case == "math":
                paths.append(d / f"locality-{version}/out.pdf")
            for path in paths:
                assert sha256(path.read_bytes()).hexdigest() == hashes[case], path
PY
python3 -B - "$out" <<'PY'
import csv
from pathlib import Path
import sys

with (Path(sys.argv[1]) / "dispatch.csv").open() as f:
    rows = list(csv.DictReader(f))
assert len(rows) == 12
for case in ("math", "paper"):
    comparisons = {}
    for version in ("before", "after"):
        group = [r for r in rows if r["version"] == version and r["case"] == case]
        assert [r["op"] for r in group] == ["Assign", "Binary", "Unless"]
        comparisons[version] = [(int(r["tested"]),int(r["matched"])) for r in group]
        total, = {int(r["total_Bcm"]) for r in group}
        print(case,version,"mispredictions", sum(int(r["Bcm"]) for r in group), "of", total)
    assert all(hit == other for (_,hit),(_,other) in zip(*comparisons.values(),strict=True))
    delta, = {x-y for (x,_),(y,_) in zip(*comparisons.values(),strict=True)}
    print(case,"fewer loop iterations",delta)
PY
