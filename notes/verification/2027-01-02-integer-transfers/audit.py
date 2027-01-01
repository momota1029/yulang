"""Cross-check outputs and split the final paired comparison by execution order."""
import csv
import sys
from collections import defaultdict
from pathlib import Path
from statistics import median

root = Path(sys.argv[1])
digests = {}
data = defaultdict(dict)
count = 0
for path in root.glob("*.csv"):
    with path.open() as f:
        for row in csv.DictReader(f):
            key = row["case"], row.get("engine", row.get("mode"))
            assert digests.setdefault(key, row["digest"]) == row["digest"], (path, key)
            count += 1
            if path.name == "decision.csv" and int(row["trial"]):
                pair = data[key[0], int(row["trial"])]
                assert row["version"] not in pair
                pair[row["version"]] = int(row["wall_ns"]) / int(row["calls"])
assert (count, len(digests)) == (7890, 12)
print(count, "observations,", len(digests), "case and execution combinations")

rates = defaultdict(list)
for (case, trial), pair in data.items():
    assert set(pair) == {"before", "direct"}
    first = next(iter(pair))
    rates[case, first].append(100 * (1 - pair["direct"] / pair["before"]))
assert len(rates) == 12
for (case, first), samples in rates.items():
    assert len(samples) == 64
    print(case, first, "first", f"{median(samples):+.2f}%", sum(x > 0 for x in samples), "/ 64")
