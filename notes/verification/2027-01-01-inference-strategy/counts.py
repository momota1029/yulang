"""Check semantic work counts per input. Include resumed and ordered waves."""
import csv
import sys
from pathlib import Path
from collections import Counter


def rows(path):
    data = {}
    for row in csv.DictReader(path.open()):
        group = data.setdefault(row["case"], {})
        key = row["stage"]
        assert key not in group
        group[key] = int(row["events"]), int(row["units"])
    assert len(data) == 43
    return data


root = Path(sys.argv[1])
old, new = (rows(root / f"{s}.csv") for s in ["control", "final"])
assert old.keys() == new.keys()
for case, a in old.items():
    b = new[case]
    for key in ("bodies", "solves", "checks", "decisions", "snapshots", "ports", "open"):
        assert a[key] == b[key], (case, key)
    assert a["sweeps"] == b["queries"], case
    assert b["sweeps"][0] == b["raw"][0], case
    assert b["span"][0] + b["matched"][0] <= a["open"][0], case
    assert b["definition"][0] <= b["consider"][0], case


def count(cases):
    stats = Counter()
    for case in cases:
        a, b = old[case], new[case]
        stats.update(open=a["open"][0], span=b["span"][0], names=b["span"][1],
                     matched=b["matched"][0], old=a["ordered"][0],
                     new=b["set"][0] + b["ordered"][0], edges=a["ordered"][1],
                     visits=b["set"][1] + b["ordered"][1], raw=b["raw"][0])
    return " ".join(f"{k}={v}" for k, v in stats.items())


print("all", count(old))
for name in list(old)[:3]:
    print(name, count([name]))
print("remaining", count(list(old)[3:]))
print("matched coverage", sum(new[c]["span"][0] + new[c]["matched"][0] > 0 for c in old))
print("changed visits", Counter((old[c]["ordered"][1] > new[c]["set"][1] + new[c]["ordered"][1]) -
                                (old[c]["ordered"][1] < new[c]["set"][1] + new[c]["ordered"][1])
                                for c in old))
