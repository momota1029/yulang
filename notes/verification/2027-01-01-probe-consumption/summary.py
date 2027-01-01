"""Recompute each group and attribute the successive changes separately."""
import csv
from pathlib import Path
import sys

rows = list(csv.DictReader((Path(sys.argv[1]) / "counts.csv").read_text().splitlines()))
assert len(rows) == 123 and [r["case"] for r in rows[:3]] == ["stationarity", "pcatools", "regression"]
for name, group in [("main43", rows[:43]), ("big3", rows[:3]), ("other40", rows[3:43]),
                    ("generated13", rows[30:43]), ("regr80", rows[43:])]:
    print(name)
    for column in list(rows[0])[2::4]:
        prefix = column.removesuffix("_old")
        values = [sum(int(r[f"{prefix}_{s}"]) for r in group) for s in ("old", "fields", "replay", "new")]
        delta = f"{100*(values[-1]/values[0]-1):+.3f}%" if values[0] else ""
        print(f"{prefix:18}", *(f"{n:8}" for n in values), delta)
