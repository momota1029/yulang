import csv
from statistics import median
import sys

rows = list(csv.DictReader(sys.stdin))
data = {(int(r["sample"]), int(r["case"]), r["build"]): r for r in rows}
builds = tuple(dict.fromkeys(r["build"] for r in rows))
assert builds == ("before", "fields")
assert len(rows) == len(data) == 4 * 35 * len(builds)
inputs = dict(corpus=range(20))
names = [f"{prefix}{width}" for width in (4, 32, 128)
         for prefix in ("read", "whole", "alias", "same", "copy")]
for i, name in enumerate(names, 20):
    inputs[name] = [i]

print("clock,case,build,median_ms,delta_pct,min_pct,max_pct")
for clock in ("cpu", "wall"):
    for name, ids in inputs.items():
        for build in builds:
            values = []
            for run in range(1, 4):
                group = [data[run, i, build] for i in ids]
                values.append(sum(int(r[clock + "_ns"]) / int(r["count"]) for r in group) / 1e6)
            if build == "before":
                base = values
            delta = [100 * (x / b - 1) for x, b in zip(values, base)]
            print(f"{clock},{name},{build},{median(values):.4f},"
                  f"{median(delta):+.2f},{min(delta):+.2f},{max(delta):+.2f}")
