"""Summarize each input, skipping the first pass for process startup."""
import csv
import sys
from collections import defaultdict
from statistics import median

print("allocator worker case prior count first_us min_us max_us second_us third_us minor max_minor switches")
for path in sys.argv[1:]:
    groups = defaultdict(list)
    with open(path) as file:
        for row in csv.DictReader(file):
            if int(row["i"]):
                groups[row["worker"], row["case"], row["other"]].append(row)
    for key, group in groups.items():
        def values(name):
            return [int(r[name]) for r in group]
        first = values("first")
        print(path.split("/")[-1].split(".")[0], *key, len(group),
              *(round(fn(first)/1000, 3) for fn in [median, min, max]),
              *(round(median(values(name))/1000, 3) for name in ["second", "third"]),
              median(values("faults")), max(values("faults")), sum(values("switches")))
