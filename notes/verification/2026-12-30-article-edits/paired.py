"""Paired wall-time ratios with the same article, round and CPU."""
from collections import defaultdict
import csv
from pathlib import Path
from statistics import median
import sys

def pairs(path):
    trials = defaultdict(dict)
    for r in csv.DictReader(path.open()):
        if int(r["trial"]) and r["engine"] in ("before", "after"):
            trials[(r["case"],r["trial"])][r["engine"]] = r
    results = defaultdict(list)
    for (case,_),table in trials.items():
        a, b = table["before"], table["after"]
        assert a["digest"] == b["digest"]
        results[case].append(int(a["wall_ns"])/int(b["wall_ns"]))
    for k,x in sorted(results.items()):
        print(path.stem, k, len(x), sum(v>1 for v in x), round(median(x),3))

if __name__ == "__main__":
    print("series edit rounds faster median_before_over_after")
    for path in sys.argv[1:]:
        pairs(Path(path))
