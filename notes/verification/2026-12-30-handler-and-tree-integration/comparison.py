"""Time relative to each available language, also without errors."""
import csv
import sys
from collections import defaultdict
from statistics import geometric_mean, median

with open(sys.argv[1]) as f:
    rows = defaultdict(lambda: defaultdict(lambda: defaultdict(list)))
    for r in csv.DictReader(f):
        if int(r["trial"]) >= 2:
            rows[r["case"]][r["engine"]][r["process"]].append(int(r["ns"]) / 1e6)
e = ("base", "plain", "jit", "Python", "Node")
times = {}
for name, engines in sorted(rows.items()):
    if "Python" not in engines and name != "physics":
        continue
    t = {k: median(map(median, observations.values())) for k, observations in engines.items()}
    times[name] = t
    print("|", name, "|", " | ".join(f"{t[k]:.4f}" if k in t else "—" for k in e), "|")
print()
for ref in e[-2:]:
    for omit in ((), ("errors",), ("errors", "gen")):
        ts = [v for name, v in times.items() if name not in omit and ref in v]
        ratios = [geometric_mean(v[k] / v[ref] for v in ts) for k in e[:3]]
        wins = [sum(v[k] < v[ref] for v in ts) for k in e[:3]]
        print(ref, ",".join(omit) or "all", len(ts), *(round(x, 4) for x in ratios), *wins)
