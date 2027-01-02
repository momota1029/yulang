import csv
from statistics import median
import sys

rows = list(csv.DictReader(sys.stdin))
data = {(int(r["sample"]), int(r["case"]), r["build"]): r for r in rows}
builds = tuple(dict.fromkeys(r["build"] for r in rows))
assert builds == ("before", "cells")
runs = max(int(r["sample"]) for r in rows) + 1
assert runs in (4, 6) and len(rows) == len(data) == runs * 20 * len(builds)
inputs = dict(corpus=range(20), large=range(3), rest=range(3, 20), fit=[4], rest_without_fit=[3, *range(5, 20)])

print("clock,case,build,median_ms,delta_pct,min_pct,max_pct")
for clock in ("cpu", "wall"):
    for name, ids in inputs.items():
        for build in builds:
            values = []
            for run in range(1, runs):
                group = [data[run, i, build] for i in ids]
                values.append(sum(int(r[clock + "_ns"]) / int(r["count"]) for r in group) / 1e6)
            if build == "before":
                base = values
            delta = [100 * (x / b - 1) for x, b in zip(values, base)]
            print(f"{clock},{name},{build},{median(values):.4f},"
                  f"{median(delta):+.2f},{min(delta):+.2f},{max(delta):+.2f}")
