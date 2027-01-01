"""Summarize measurements excluding trial zero, using paired observations."""
from collections import defaultdict
import csv
from statistics import median
import sys

def summary(path):
    cases = defaultdict(lambda: defaultdict(dict))
    checksum = {}
    for row in csv.DictReader(open(path)):
        key = (row["case"], row.get("mode", row.get("engine")))
        i = int(row["trial"])
        if "digest" in row:
            assert checksum.setdefault(key, row["digest"]) == row["digest"]
        if not i:
            continue
        for clock in ["wall_ns", "cpu_ns"]:
            if clock in row:
                ns = int(row[clock]) / int(row.get("calls", 1))
                cases[(*key, clock)][row["version"]][i] = ns / 1e6
    print(path)
    for (name, mode, clock), versions in cases.items():
        if "before" not in versions:
            for version, series in versions.items():
                print(name, version, clock, show(series))
            continue
        base = versions.pop("before")
        for version, series in versions.items():
            assert base.keys() == series.keys()
            rates = [100 * (1-series[i]/base[i]) for i in base]
            print(name, mode, clock, version, show(base), show(series),
                  f"{median(rates):+.1f}%", f"{sum(r>0 for r in rates)}/{len(rates)}")


def show(data):
    xs = data.values()
    return f"{median(xs):.5g}[{min(xs):.5g},{max(xs):.5g}]"


for path in sys.argv[1:]:
    summary(path)
