"""Show every range as well as trial-by-trial wins over the original CLI."""
from collections import defaultdict
import csv
from statistics import median
import sys


def report(path):
    cases = defaultdict(lambda: defaultdict(dict))
    with open(path) as f:
        for r in csv.DictReader(f):
            k = int(r["trial"])
            if k > 0:
                case = cases[r["case"]]
                key = r["engine"] + "-" + r["cache"]
                assert k not in case[key]
                case[key][k] = int(r["wall_ns"]) / 1e6
    print("case engine-mode n min_ms median_ms max_ms faster_than_main")
    for name, case in sorted(cases.items()):
        base = case["Main-default"]
        for key, values in sorted(case.items()):
            assert values.keys() == base.keys()
            xs = list(values.values())
            wins = sum(x < base[i] for i, x in values.items())
            print(name, key, len(xs), *(round(f(xs), 3) for f in (min, median, max)), wins)


if __name__ == "__main__":
    report(sys.argv[1])
