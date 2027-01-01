"""Check coverage, result equality and both execution orders."""
import csv
from collections import defaultdict
from pathlib import Path
from statistics import median
import sys

root = Path(sys.argv[1])
digests = {}
total = 0
for name, trials, cases in [
    ("quick", 3, 6), ("confirm", 96, 6), ("reverse", 96, 6), ("long", 24, 2),
    ("cli", 3, 6), ("restart", 15, 2), ("cold", 4, 1),
]:
    data = defaultdict(dict)
    with (root / (name + ".csv")).open() as f:
        for r in csv.DictReader(f):
            key = r["case"], r.get("engine", r.get("mode"))
            assert digests.setdefault(key, r["digest"]) == r["digest"], (name, key)
            if "mode" in r and r["mode"] == "same":
                assert digests[key[0], "cold"] == r["digest"]
            pair = data[key, int(r["trial"])]
            assert r["version"] not in pair
            pair[r["version"]] = int(r["wall_ns"]) / int(r.get("calls", 1))
            total += 1
    keys = {k for k, i in data}
    assert len(keys) == cases and len(data) == cases*(trials+1)
    rates = defaultdict(list)
    for key in sorted(keys):
        for i in range(trials+1):
            pair = data[key, i]
            assert set(pair) == {"before", "final"}
            if i > 0:
                rates[key, next(iter(pair))].append(100*(1-pair["final"]/pair["before"]))
        if name in ("confirm", "reverse", "long"):
            for first in ("before", "final"):
                xs = rates[key, first]
                assert len(xs) == trials//2
                print(name, key[0], first, "first", f"{median(xs):+.2f}%", sum(x > 0 for x in xs), "/", len(xs))
print(total, "observations,", len(digests), "case and execution combinations")
