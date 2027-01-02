"""Classify storage reads. Include only comparisons with a captured left operand."""
from collections import Counter
from pathlib import Path
import csv
import sys

out = csv.writer(sys.stdout, lineterminator="\n")
out.writerow(("input", "type", "reads", "sites", "eq_cell_text", "0-4", "5-8", "9-12", "13-14", "15+"))
for file in sorted(Path(sys.argv[1]).glob("*.trace")):
    reads, sites, short = Counter(), set(), Counter()
    for line in file.open():
        if not line.startswith("lit "):
            continue
        _, to, pos, op, lhs, ty, size = line.split()
        reads[ty] += 1
        sites.add((to, pos, ty))
        if (ty, op, lhs) == ("text", "TextEq", "1"):
            short[int(size)] += 1
    def bins():
        return [sum(n for size, n in short.items() if a <= size < b)
                for a, b in zip((0, 5, 9, 13, 15), (5, 9, 13, 15, float('inf')))]
    for ty in ["all", *sorted(reads)]:
        out.writerow([file.stem, ty, sum(reads.values()) if ty == "all" else reads[ty],
                      sum(ty in ("all", s[-1]) for s in sites),
                      *([sum(short.values()), *bins()] if ty in ("all","text") else [""] * 6)])
