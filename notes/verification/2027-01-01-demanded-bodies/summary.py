"""Disaggregate solve_in by its caller and compare the isolated method series."""
import csv
from collections import Counter, defaultdict
from pathlib import Path
import sys

root, out = map(Path, sys.argv[1:])
out.mkdir(parents=True, exist_ok=True)
versions = ("control", "final")


def bodies(build):
    calls, nodes = defaultdict(Counter), defaultdict(set)
    names = []
    for line in (root / (build + ".err")).read_text().splitlines():
        if line.startswith("file "):
            name = line.split()[1]
            names.append(name)
        elif line.startswith("decl "):
            _, node, library = line.split()
            calls[name]["bundled" if library == "true" else "client"] += 1
            nodes[name].add(node)
        elif line.startswith("origin "):
            _, site, _, _ = line.split()
            if site == "source.rs:857":
                continue  # Counted by decl.
            calls[name][site] += 1
    with (root / (build + ".csv")).open() as src:
        for row in csv.DictReader(src):
            if row["stage"] == "bodies":
                assert sum(calls[row["case"]].values()) == int(row["total"])
    assert len(names) == len(set(names)) == 123
    total = sum((calls[k] for k in names[:26]), Counter())
    print(build, sum(total.values()), total)
    a, b = names[:2]
    print(a, len(nodes[a]), b, len(nodes[b]), "common", len(nodes[a] & nodes[b]))
    return [(k, calls[k], len(nodes[k])) for k in names[:26]]


with (out / "origins.csv").open("w") as dest:
    writer = csv.writer(dest, lineterminator="\n")
    writer.writerow(["build", "case", "kind", "count"])
    for side in versions:
        for name, counts, distinct in bodies(side):
            for site, n in sorted(counts.items()):
                writer.writerow([side, name, site, n])
            writer.writerow([side, name, "distinct_leaders", distinct])


def series(build):
    rows = {}
    with (root / ("series-" + build + ".csv")).open() as f:
        for row in csv.DictReader(f):
            if row["case"] == "one001":
                continue  # Pay the common prelude cost once before measuring.
            if row["stage"] in ("bodies", "solves", "ports"):
                assert row["entry"] == row["total"]
                rows[(row["case"], row["target"], row["stage"])] = int(row["total"])
    return rows


a, b = map(series, versions)
assert len(a) == 18 * 3 and list(a) == list(b)
with (out / "series.csv").open("w") as dest:
    writer = csv.writer(dest, lineterminator="\n")
    writer.writerow(["case", "target", "stage", "old", "new"])
    for k in a:
        writer.writerow([*k, a[k], b[k]])
