"""Classify actual integer constant reads in the checked Script evaluator."""
from collections import Counter
import csv
from pathlib import Path
import sys

w = csv.writer(sys.stdout, lineterminator="\n")
w.writerow("case op side reads sites zero one minus other_i32 larger".split())
for trace in sorted(Path(sys.argv[1]).glob("*.trace")):
    bins, sites, all_reads = {}, {}, 0
    for line in trace.open():
        if line.startswith("other"):
            all_reads += 1
        if not line.startswith("num "):
            continue
        _, to, position, op, side, number = line.split()
        n = int(number)
        bucket = {0: "zero", 1: "one", -1: "minus"}.get(n, "other" if -(2**31) <= n < 2**31 else "larger")
        for key in ((op, side), ("all", "-")):
            sites.setdefault(key, set()).add((to, position))
            bins.setdefault(key, Counter())[bucket] += 1
    for key, c in sorted(bins.items()):
        w.writerow([trace.stem, *key, sum(c.values()), len(sites[key]),
                    *[c[k] for k in ("zero", "one", "minus", "other", "larger")]])
    w.writerow([trace.stem, "nonint", "-", all_reads, *([""] * 6)])
