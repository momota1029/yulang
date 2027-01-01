"""Compare trial records for identical logical work and identical cut populations."""
import csv
from pathlib import Path
import sys

root, out = map(Path, sys.argv[1:])
out.mkdir(parents=True, exist_ok=True)
fields = ["snapshots", "snapshot_ports", "decisions", "decision_ports",
          "leaf", "leaf_ports", "operator", "operator_ports", "resumed", "resume_ports"]


def read(side):
    with (root / (side + ".err")).open() as f:
        rows = {name: list(map(int, values)) for name, *values in csv.reader(f)}
    assert len(rows) == 123
    assert all(len(x) == (14 if side == "hy" else 12) for x in rows.values())
    return rows


a, b, c = read("old"), read("new"), read("hy")
assert list(a) == list(b) == list(c)
for side in ("new", "hy"):
    assert (root / "old.csv").read_bytes() == (root / (side + ".csv")).read_bytes()
with (out / "branches.csv").open("w") as f:
    w = csv.writer(f, lineterminator="\n")
    w.writerow(["case", *fields, "leaf_saved", "operator_saved", "leaf_edits", "operator_edits",
                "copied_at_fork", "copied_on_edit"])
    for k in a:
        assert a[k][:10] == b[k][:10] and b[k] == c[k][:12], k
        assert a[k][5] == a[k][10] and a[k][7] == a[k][11]
        w.writerow([k, *a[k], *c[k][10:]])

for label, lo, hi in [("main43", 0, 43), ("large3", 0, 3), ("other40", 3, 43),
                      ("generated13", 30, 43), ("extra80", 43, 123)]:
    keys = list(a)[lo:hi]
    print(label, "trials", sum(a[k][4] + a[k][6] > 0 for k in keys),
          "smaller", sum(sum(a[k][-2:]) > sum(b[k][-2:]) for k in keys),
          "larger", sum(sum(a[k][-2:]) < sum(b[k][-2:]) for k in keys))
    print("base", *[sum(col) for col in zip(*(a[k] for k in keys))])
    print("edits", *[sum(col) for col in zip(*(c[k][10:] for k in keys))])
