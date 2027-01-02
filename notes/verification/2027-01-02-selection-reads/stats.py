"""Separate transfer to a selected field from other reads and saved values."""
from collections import Counter, defaultdict
from pathlib import Path
import csv
import sys

root = Path(sys.argv[1])
out = csv.writer(sys.stdout, lineterminator="\n")
out.writerow("case pc slot width kind total read forwarded other cloned saved restored unread unused always_unused".split())
links = []
for trace in sorted(root.glob("*.trace")):
    fields = defaultdict(Counter)
    sites = defaultdict(Counter)
    edges = Counter()
    for line in trace.read_text().splitlines():
        if not line.startswith("site "):
            continue
        pc, base, width, field, kind, parent, *row = map(int, line[5:].translate(
            str.maketrans("", "", ",[]")).split())
        assert len(row) == 9 and field < width
        assert row[6] <= row[5] <= row[4]
        site = pc, base, width, ("copy", "pair", "rows")[kind]
        for i, n in enumerate(row):
            sites[site][i] += n
            fields[site, field][i] += n
        if parent:
            edges[parent-1,pc] += row[0]
    for (site, field), row in fields.items():
        if row[0] == row[8]:
            sites[site][9] += row[0]
    ordered = sorted(sites.items(), key=lambda item: -item[1][0])
    for site, row in ordered:
        out.writerow([trace.stem, *site, *(row[i] for i in range(10))])
    for (source, dest), n in edges.most_common():
        links.append([trace.stem, source, dest, n])
    print(trace.stem, "total", [sum(r[i] for r in sites.values()) for i in range(10)],
          "links", edges.most_common(7), file=sys.stderr)

with Path(sys.argv[2]).open("w") as f:
    writer = csv.writer(f, lineterminator="\n")
    writer.writerow("case from_pc to_pc transfers".split())
    writer.writerows(links)
