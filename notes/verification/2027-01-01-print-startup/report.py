"""Summarize one warm-up and three measured launches per configuration."""
from collections import defaultdict
import csv
from statistics import median
import sys

for name in sys.argv[1:]:
    groups = defaultdict(list)
    with open(name) as f:
        for row in csv.DictReader(f):
            if row["trial"] != "0":
                groups[row["engine"],row["mode"]].append(row)
    print("engine mode median_ms min_ms max_ms median_cpu_ms bytes")
    for (engine,mode),rows in sorted(groups.items()):
        assert len(rows)==3
        wall = [int(r["wall_ns"])/1e6 for r in rows]
        cpu = [int(r["cpu_ns"])/1e6 for r in rows]
        print(engine,mode,*(f"{x:.1f}" for x in
              (median(wall),min(wall),max(wall),median(cpu))),rows[0]["stored"])
