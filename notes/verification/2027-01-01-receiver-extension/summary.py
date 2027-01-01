"""Recompute the counts and thread CPU summaries for the extra inputs."""
from pathlib import Path
from statistics import median
import csv
import json
import sys

out = Path(sys.argv[1])
rows = list(csv.DictReader((out / "counts.csv").read_text().splitlines()))
assert len(rows) == 141
for name, group in [("main43", rows[:43]), ("big3", rows[:3]), ("other40", rows[3:43]),
                    ("regression80", rows[43:123])]:
    print(name)
    for key in ("decisions", "decisions_ports", "snapshots", "snapshots_ports",
                "checks", "checks_ports", "ports", "open"):
        a, b = [sum(int(r[key + "_" + s]) for r in group) for s in ["old", "new"]]
        print(f"{key:18} {a:9} -> {b:9}  {(b / a - 1) * 100:+.3f}%" if a else (key, a, b))

times = {}
for line in (out / "scale.jsonl").read_text().splitlines():
    r = json.loads(line)
    times[r["case"], r["build"], r["sample"]] = r["cpu_ns"] / r["count"] / 1e6
assert len(times) == 13 * 2 * 4
for case in dict.fromkeys(k for k, _, _ in times):
    old, new = [[times[case, s, i] for i in range(1, 4)] for s in ("baseline", "candidate")]
    ratios = [100 * (y / x - 1) for x, y in zip(old, new)]
    print(f"{case:10} {median(old):.4f} -> {median(new):.4f} ms  "
          f"{median(ratios):+.2f}% [{min(ratios):+.2f}, {max(ratios):+.2f}]")
