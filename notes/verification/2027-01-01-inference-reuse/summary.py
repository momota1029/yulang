"""Per check (ms). For sums use the time for one pass, adjusting for batch counts."""
import json
from pathlib import Path
from statistics import median
import sys

rows = [json.loads(line) for line in Path(sys.argv[1]).read_text().splitlines()]
names = list(dict.fromkeys(r["case"] for r in rows))
pairs = max(r["sample"] for r in rows)
assert pairs in (3, 5)
assert len(names) == 27 and len(rows) == (pairs + 1) * 2 * len(names)
assert names[:3] == ["stationarity", "regression", "pcatools"]
assert all(n.startswith("cold-") for n in names[-3:])
assert len({r["cpu"] for r in rows}) == 1
batches = {}
samples = {}
for row in rows:
    name = row["case"]
    assert batches.setdefault(name, row["count"]) == row["count"]
    key = (name, row["sample"], row["build"])
    assert key not in samples
    samples[key] = row


def show(values):
    return f"{median(values):.3f} [{min(values):.3f}, {max(values):.3f}]"


for clock in ["cpu_ns", "wall_ns"]:
    print(clock)
    print("| case | baseline ms | candidate ms | paired Δ (%) |")
    print("|---|---:|---:|---:|")
    groups = [(n, [n]) for n in names]
    groups.extend([("suite43", names[:20]), ("other40", names[3:20]),
                   ("warm3", names[:3]), ("cold3", names[-3:])])
    for label, group in groups:
        old, new = [
            [sum(samples[n, i, side][clock] / batches[n] for n in group) / 1e6
             for i in range(1, pairs + 1)]
            for side in ["baseline", "candidate"]
        ]
        delta = [100 * (y / x - 1) for x, y in zip(old, new)]
        print(f"| {label} | {show(old)} | {show(new)} | {show(delta)} |")
