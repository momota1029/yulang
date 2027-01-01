"""Compare a single pass, dividing each group's measured total by its batch count."""
import csv
from itertools import combinations
from statistics import median
import sys

rows = list(csv.DictReader(open(sys.argv[1])))
cases = list(dict.fromkeys(row["case"] for row in rows))
samples = sorted(set(int(row["sample"]) for row in rows) - {0})
assert cases[:3] == ["stationarity", "regression", "pcatools"] and len(cases) == 20
assert samples in ([1, 2, 3], [1, 2, 3, 4, 5])
sides = ("before", "seed", "equal")


def describe(values):
    return f"{median(values):.3f} [{min(values):.3f}, {max(values):.3f}]"


for clock in ("wall_ns", "cpu_ns"):
    print(clock)
    values = {}
    for sample in samples:
        batch = [r for r in rows if int(r["sample"]) == sample and r["clock"] == clock]
        assert [r["case"] for r in batch] == cases
        for side in sides:
            for r in batch:
                values[sample, side, r["case"]] = int(r[side]) / int(r["count"]) / 1e6

    def totals(side, group):
        return [sum(values[i, side, k] for k in group) for i in samples]

    def change(a, b, group):
        return [(y/x-1)*100 for x, y in zip(totals(a, group), totals(b, group))]

    for group, label in ((cases, "all"), (cases[:3], "large"), (cases[3:], "rest")):
        for side in sides:
            print(label, side, "ms", describe(totals(side, group)))
        for a, b in combinations(sides, 2):
            diffs = change(a, b, group)
            print(label, a, "->", b, "%", describe(diffs), "faster",
                  sum(d < 0 for d in diffs), "/", len(diffs), "samples,",
                  sum(median(change(a, b, [k])) < 0 for k in group), "/", len(group), "groups")
