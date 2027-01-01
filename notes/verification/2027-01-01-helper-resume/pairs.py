"""Sensitivity check using the 18 near-in-time pairs in each comparison."""
import csv
from pathlib import Path
from statistics import median
import sys

where = Path(sys.argv[1])
print("run", "mode", "cpu", "case", "median_ratio", "faster", "slower", sep="\t")
for run in ("initial", "recheck"):
    root = where if run == "initial" else where / run
    for path in sorted(root.glob("*-*/linear.csv")):
        mode, cpu = path.parent.name.split("-")
        with path.open() as f:
            rows = list(csv.DictReader(f))
        for name in sorted({x["case"] for x in rows}):
            groups = {}
            for x in rows:
                if x["case"] != name or x["group"] == "-1":
                    continue
                group = groups.setdefault((x["session"], x["group"]), {})
                assert x["engine"] not in group
                group[x["engine"]] = float(x["median_ns"])
            assert len(groups) == 18
            ratios = [v["base"] / v["jit"] for v in groups.values()]
            print(run, mode, cpu, name, round(median(ratios), 5), sum(t > 1 for t in ratios),
                  sum(t < 1 for t in ratios), sep="\t")
