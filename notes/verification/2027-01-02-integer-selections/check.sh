#!/usr/bin/env bash
# Run at the repository root. With a second argument also check the PDFs.
set -euo pipefail
out=$(realpath "$1")
python3 -B - "$out" <<'PY'
from collections import Counter
import csv
from pathlib import Path
import sys

root = Path(sys.argv[1])


def counts(name):
    cases, units = {}, {}
    with (root / (name + ".csv")).open() as f:
        for r in csv.DictReader(f):
            pair = r["op"], r["side"]
            case = cases.setdefault(r["case"], Counter())
            assert pair not in case
            case[pair] = int(r["reads"])
            if r["op"] in ("atom", "branch", "rows"):
                units.setdefault(r["case"], Counter())[pair] = sum(int(r[k]) for k in ("zero","one","minus"))
    return cases, units


(before, selected), (after, remaining) = counts("before"), counts("after")
assert before.keys() == after.keys() and len(before) == 8
for name, a in before.items():
    b = after[name]
    expected = selected.get(name, Counter())
    assert not sum(remaining.get(name, {}).values())
    expected["all", "-"] = sum(expected.values())
    assert a == b + expected, (name, a, b, expected)
    print(name, a["all", "-"], b["all", "-"], expected["all", "-"], "inlined")
PY
# Reuse the input, timing and digest checks. The previous literal counts
# no longer apply. run_session was inlined only in the baseline.
sed '/^before, after = read("before")/,/^for r in read("records"):/{
    /^for r in read("records"):/!d
}
/^# Reuse the print/,$d' notes/verification/2027-01-02-integer-operands/check.sh | bash -s -- "$@"
sed '/^for tag in ("before", "after"):/,/^$/d
    s/, "run_session"//
' notes/verification/2027-01-02-print-transfers/report.py | python3 -B - "$@"
python3 -B notes/verification/2027-01-02-print-reduction/repeat.py "$out"
python3 -B - "$out" <<'PY'
import csv
from pathlib import Path
from statistics import median
import sys

root = Path(sys.argv[1])
with (root / "long.csv").open() as f:
    digest, = {r["digest"] for r in csv.DictReader(f) if r["case"] == "paragraphs"}
times = {"before": [], "after": []}
for order in times:
    with (root / "longer" / f"prose-{order}.csv").open() as f:
        rows = list(csv.DictReader(f))
    assert len(rows) == 130
    assert all(r["digest"] == digest and r["case"] == "paragraphs" and r["calls"] == "1" for r in rows)
    for version in times:
        samples = [r for r in rows if r["version"] == version]
        assert [int(r["trial"]) for r in samples] == list(range(65))
        times[version].extend(int(r["wall_ns"]) / 1e6 for r in samples[1:])
for version, values in times.items():
    print("longer", version, f"{median(values):.3f} [{min(values):.3f}, {max(values):.3f}]")
rates = [100*(1-y/x) for x,y in zip(times["before"], times["after"], strict=True)]
print("longer", f"{median(rates):+.2f}%", sum(r>0 for r in rates), "of", len(rates))
PY
python3 -B - "$@" <<'PY'
import csv
from hashlib import sha256
from pathlib import Path
import sys

root = Path(sys.argv[1])
with (root / "dispatch.csv").open() as f:
    rows = list(csv.DictReader(f))
assert len(rows) == 12
with (root / "wall.csv").open() as f:
    hashes = {r["case"]: r["pdf_sha256"] for r in csv.DictReader(f) if r["version"] == "before"}
for case in ("math", "paper"):
    observed = {}
    for version in ("before", "after"):
        ops = [r for r in rows if r["case"] == case and r["version"] == version]
        assert [r["op"] for r in ops] == ["Assign", "Binary", "Unless"]
        observed[version] = [(int(r["tested"]), int(r["matched"])) for r in ops]
        (a, x), (b, y), (c, z) = observed[version]
        assert a-x == b and b-y == c and 0 <= z <= c
        total, = {int(r["total_Bcm"]) for r in ops}
        misses = sum(int(r["Bcm"]) for r in ops)
        print(case, version, "dispatch", misses, "of", total, f"{100*misses/total:.2f}%")
        if len(sys.argv) == 3:
            d = Path(sys.argv[2])
            paths = [d / f"paired-{version}-{case}-{i}/article.pdf" for i in range(6)]
            paths.append(d / f"dispatch-{version}-{case}/out.pdf")
            if case == "math":
                paths.append(d / f"locality-{version}/out.pdf")
            for path in paths:
                assert sha256(path.read_bytes()).hexdigest() == hashes[case], path
    assert observed["before"] == observed["after"]
PY
