"""Retain every duration and verify every answer, including warm-up runs."""
from pathlib import Path
from statistics import median
import sys

rows = {}
for line in Path(sys.argv[1]).read_text().splitlines()[1:]:
    cpu, language, count, trial, ns, value = line.split()
    count, trial, ns, value = map(int, [count, trial, ns, value])
    assert value == {64: 24454400, 4096: 5864195360000}[count]
    group = rows.setdefault((cpu, language, count), [])
    assert trial == len(group) - 16 and ns >= 0
    group.append(ns)
assert len(rows) == 20
print("cpu", "language", "steps", "median_ns", "min_ns", "max_ns", sep="\t")
for key, group in rows.items():
    assert len(group) == 47
    sample = group[16:]
    print(*key, median(sample), min(sample), max(sample), sep="\t")
