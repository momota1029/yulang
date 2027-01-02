"""How much of an eagerly prepared set of scalar operations receives dispatches?"""
import csv
from pathlib import Path
import sys

out = csv.writer(sys.stdout, lineterminator="\n")
out.writerow(["case", "width", "all_sites", "hits", "active_sites", "sites_in_reached_blocks",
              "sites_for_half", "sites_for_90_percent"])
for case in ("paper", "math", "rows", "fit"):
    lines = (Path(sys.argv[1]) / (case + ".trace")).read_text().splitlines()
    assert lines[0] == f"session {len(lines)-1}"
    candidates = {}
    reached = set()
    for pc, line in enumerate(lines[1:]):
        n, op, *_ = line.split()
        if int(n):
            reached.add(pc)
        if op in ("Assign", "Binary"):
            candidates[pc] = int(n)
    hits = sum(candidates.values())
    ordered = sorted(candidates.values(), reverse=True)
    active = sum(bool(v) for v in ordered)

    def cover(percent):
        total = 0
        for count, v in enumerate(ordered, 1):
            total += v
            if total * 100 >= percent * hits:
                return count
        raise ValueError("empty trace")

    for width in (1, 16, 64, 256):
        blocks = {pc // width for pc in reached}
        sites = sum(pc // width in blocks for pc in candidates)
        out.writerow([case, width, len(ordered), hits, active, sites, cover(50), cover(90)])
