"""Exclude transition between cases. Compare like orders within each session."""
from collections import defaultdict
import csv
from statistics import geometric_mean, median
import sys

print("case base_us jit_us speedup min_speedup max_speedup base_first jit_first cpu_speedup")
groups = defaultdict(list)
with open(sys.argv[1]) as f:
    for row in csv.DictReader(f):
        if row["sample"] != "0":
            groups[row["case"]].append(row)
ratios = []
for name, rows in sorted(groups.items()):
    assert len(rows) == 18
    times = defaultdict(list)
    for first in ["base", "jit"]:
        for session in range(3):
            pair = [row for row in rows if row["first"] == first and int(row["session"]) == session]
            assert len(pair) == 3
            for key in ("base", "jit", "base_cpu", "jit_cpu"):
                times[key].append(median(int(r[key+"_ns"]) for r in pair) / 1000)
    def ratios_for(field):
        a, b = [times[k+field] for k in ["base", "jit"]]
        return [x/y for x,y in zip(a, b)]
    both = ratios_for("")
    def matched(values):
        return [geometric_mean([values[i], values[i+3]]) for i in range(3)]
    speed = matched(both)
    ratios.append(median(speed))
    print(name, *(round(n, 5) for n in (median(matched(times["base"])), median(matched(times["jit"])),
        median(speed), min(speed), max(speed), median(both[:3]), median(both[3:]),
        median(matched(ratios_for("_cpu"))))))
print("geomean_speedup", round(geometric_mean(ratios), 6))
