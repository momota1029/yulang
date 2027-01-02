"""One traversal per observed model. Pool ns by paired block before taking ratios."""
import csv
from pathlib import Path
from statistics import median
import sys

path = Path(sys.argv[1])
with path.open() as file:
    rows = list(csv.DictReader(file))
with Path(sys.argv[2]).open() as file:
    expected = [r for r in csv.DictReader(file) if r["pass"] == "0"]
assert len(rows) == 6 * len(expected) == 258
methods = ("original", "drain", "delay", "both")
times = {key: [] for key in methods}
for sample in range(6):
    selected = [r for r in rows if int(r["sample"]) == sample]
    for actual, base in zip(selected, expected, strict=True):
        assert actual["file"] == base["file"] and actual["calls"] == base["checks"]
    if sample:
        for key in methods:
            times[key].append(sum(int(r[key]) / int(r["repeats"]) for r in selected)/1e6)


def describe(array):
    return f"{median(array):.4f} [{min(array):.4f}, {max(array):.4f}]"


for key in methods:
    print(key, "ms", describe(times[key]))
    for other in (("original", "drain", "delay") if key == "both" else ("original",)):
        if key != other:
            diffs = [100*(y/x-1) for x, y in zip(times[other], times[key])]
            print(other, "->", key, "%", describe(diffs),
                  "faster", sum(d < 0 for d in diffs), "/", len(diffs))
