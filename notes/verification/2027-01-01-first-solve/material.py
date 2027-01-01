"""Aggregate total materialized contents in the first pass through each input."""
import csv
from pathlib import Path
import sys

root, out = map(Path, sys.argv[1:])
out.mkdir(parents=True, exist_ok=True)
fields = ("ports", "slots", "joins", "arrows", "bytes", "possible", "entries", "division", "index")


def read(build):
    with (root / (build + ".err")).open() as f:
        rows = {case: list(map(int, values)) for case, *values in csv.reader(f)}
    assert len(rows) == 123
    assert all(len(values) == len(fields) for values in rows.values())
    return rows


a, b, c = read("before"), read("final"), read("hy")
assert list(a) == list(b) == list(c)
for side in ("final", "hy"):
    assert (root / "before.csv").read_bytes() == (root / (side + ".csv")).read_bytes()
with (out / "material.csv").open("w") as f:
    w = csv.writer(f, lineterminator="\n")
    w.writerow(["case"] + [field + "_" + side for field in fields for side in ("old", "new", "hybrid")])
    for case in a:
        w.writerow([case] + [item for pair in zip(a[case], b[case], c[case]) for item in pair])

for label, lo, hi in [("main43", 0, 43), ("large3", 0, 3), ("other40", 3, 43),
                      ("generated13", 30, 43), ("all", 0, 123)]:
    keys = list(a)[lo:hi]
    print(label, "smaller", sum(a[k][4] > b[k][4] for k in keys),
          "larger", sum(a[k][4] < b[k][4] for k in keys))
    for i, name in enumerate(fields):
        print(name, sum(a[k][i] for k in keys), sum(b[k][i] for k in keys), sum(c[k][i] for k in keys))
