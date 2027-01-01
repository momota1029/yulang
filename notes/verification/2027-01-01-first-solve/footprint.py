"""Compare the measured mutable footprint with the corresponding clone lengths."""
import csv
from pathlib import Path
import sys

root, out = map(Path, sys.argv[1:])
assert (root / "touch.csv").read_bytes() == (root / "final.csv").read_bytes()
with (root / "touch.err").open() as f, (root / "final.err").open() as g:
    rows = []
    for new, ref in zip(csv.reader(f), csv.reader(g), strict=True):
        assert new[:10] == ref
        copied = int(ref[1])
        points, b8, b32, b128, bulk = map(int, new[10:])
        assert 0 <= points <= b8 <= b32 <= b128 <= copied
        rows.append([ref[0], copied, points, b8, b32, b128, bulk])

assert len(rows) == 123
with (out / "touched.csv").open("w") as f:
    w = csv.writer(f, lineterminator="\n")
    w.writerow(["case", "copied", "points", "block8", "block32", "block128", "bulk_visits"])
    w.writerows(rows)
for label, lo, hi in [("main43", 0, 43), ("large3", 0, 3), ("other40", 3, 43),
                      ("generated13", 30, 43), ("all", 0, 123)]:
    print(label, *[sum(col) for col in list(zip(*rows[lo:hi]))[1:]])
