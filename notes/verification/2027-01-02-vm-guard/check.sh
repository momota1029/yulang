#!/usr/bin/env bash
# From the repository root. Optionally supply the measurement tree for PDF checks.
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


for case in ("paper", "math"):
    dispatch = [r for r in read("dispatch") if r["case"] == case]
    assert len(dispatch) == 6
    for version in ("before", "after"):
        seq = [r for r in dispatch if r["version"] == version]
        assert [x["op"] for x in seq] == ["Assign", "Binary", "Unless"]
        for left, right in zip(seq, seq[1:]):
            assert int(left["tested"]) - int(left["matched"]) == int(right["tested"])
        print(case, version, "simulated misses", sum(int(r["Bcm"]) for r in seq))
paths = read("paths")
assert len(paths) == 5 and {r["case"] for r in paths} == {"math","paper","fit","tiers","rows"}
for r in paths:
    name = r["case"]
    guards = [e for e in read("guards") if e["case"] == name]
    assert sum(int(e["count"]) for e in guards) == int(r["guards"])
    same = Counter()
    for e in guards:
        assert 0 <= int(e["unwind"]) <= int(e["with_handlers"]) <= int(e["count"])
        assert 0 <= int(e["discard"]) <= int(e["with_choices"]) <= int(e["count"])
        if e["test"] == "same":
            same[e["producer"]] += int(e["count"])
    a, b = int(r["dispatch"]), int(r["remaining"])
    assert a - b == same.total() - int(r["cold"]) == int(r["forwarded"])
    assert 0 <= int(r["cold"]) <= int(r["retries"])
    print(name, a, b, f"{100*(1-b/a):.2f}%", dict(same))
PYTHON

# Apply the shared checks for table outputs, timings, digests and retained PDFs.
sed '/^before, after = read("before")/,/^for r in read("records"):/{
    /^for r in read("records"):/!d
}
/^# Reuse the print/,$d' notes/verification/2027-01-02-integer-operands/check.sh | bash -s -- "$@"
sed '/^for tag in ("before", "after"):/,/^$/d
    s/, "run_session"//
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
