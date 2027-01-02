#!/usr/bin/env bash
# Run at the repository root. Optional second argument checks the original PDFs.
set -euo pipefail
out=$(realpath "$1")
python3 -B - "$out" <<'PY'
from collections import Counter
import csv
from pathlib import Path
from statistics import median
import sys

root = Path(sys.argv[1])


def read(name):
    with (root / (name + ".csv")).open() as stream:
        return list(csv.DictReader(stream))


before, after = read("before"), read("after")
target = {"Add", "Sub", "Mul", "Eq", "Less", "Greater"}
cases = {r["case"] for r in before}
assert len(cases) == 8 and cases == {r["case"] for r in after}
for case in sorted(cases):
    expected = Counter()
    for r in before:
        if r["case"] == case and r["op"] in target and r["side"] in ("left", "right"):
            expected[r["op"], r["side"]] += int(r["reads"]) - int(r["larger"])

    def counts(rows):
        return Counter({(r["op"], r["side"]): int(r["reads"]) for r in rows if r["case"] == case})

    a, b = counts(before), counts(after)
    expected["all", "-"] = sum(expected.values())
    assert a == b + expected, (case, a, b, expected)
    print(case, a["all", "-"], b["all", "-"], expected["all", "-"], "inlined")

for r in read("records"):
    for field in ("bytes", "sha256"):
        assert r["before_" + field] == r["after_" + field]

rows = read("tables")
assert len(rows) == 2 * 4 * 130
for case in ["tiers", "rows"]:
    measured = []
    for v in ("before", "after", "python", "node"):
        sample = [r for r in rows if r["case"] == case and r["version"] == v]
        assert [int(r["trial"]) for r in sample] == list(range(130))
        assert all(r["engine"] == (v if v in ("python", "node") else "script") for r in sample)
        values = [int(r["ns"])*1e-6 for r in sample if int(r["trial"]) % 65]
        measured.append(values)
        print(case, v, sample[0]["engine"], median(values), min(values), max(values))
    rates = [100*(1-y/x) for x,y in zip(*measured[:2], strict=True)]
    print(case, "paired reduction (%)", median(rates), sum(r>0 for r in rates),
          "each order", median(rates[:64]), median(rates[64:]))

for case in ("effects", "moments", "fit"):
    reference, = {r["digest"] for r in read("pilot") if r["case"] == case}
    times = {"before": [], "after": []}
    for first in times:
        for v in times:
            obs = [r for r in read("short-" + first) if r["case"] == case and r["version"] == v]
            assert [int(r["trial"]) for r in obs] == list(range(65))
            assert all(r["digest"] == reference for r in obs)
            times[v].extend(int(r["wall_ns"])/int(r["calls"])/1000 for r in obs[1:])
    rates = [100*(1-y/x) for x,y in zip(times["before"], times["after"], strict=True)]
    for v, values in times.items():
        print(case, v, "us", median(values), min(values), max(values))
    print(case, "paired reduction (%)", median(rates), sum(r>0 for r in rates),
          "each order", median(rates[:64]), median(rates[64:]))

pdf, = {r["pdf_sha256"] for r in read("wall") if r["case"] == "math" and r["version"] != "typst"}
startup = read("startup")
assert len(startup) == 8
assert all(r["pdf_sha256"] == pdf and r["cache_bytes"] == "0" for r in startup)
for v in ("before", "after"):
    rows = [r for r in startup if r["version"] == v and int(r["trial"])]
    assert [int(r["trial"]) for r in rows] == [1, 2, 3]
    for key in ("wall_ns", "sys_ns"):
        values = [int(r[key])*1e-6 for r in rows]
        print("startup", v, key, "ms", median(values), min(values), max(values))
PY
# Reuse the print and digest checks without the old transfer counters.
sed '/^for tag in ("before", "after"):/,/^$/d' notes/verification/2027-01-02-print-transfers/report.py |
    python3 -B - "$@"
