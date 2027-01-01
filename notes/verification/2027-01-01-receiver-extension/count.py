"""Compare counters only at matched input and stage boundaries."""
import csv
from pathlib import Path
import sys

root, out = map(Path, sys.argv[1:])
stages = ["decisions", "snapshots", "checks", "ports", "open"]
fields = [("total", ""), ("total_units", "_ports")]
with (out / "counts.csv").open("w") as f:
    table = csv.writer(f, lineterminator="\n")
    names = [k + suffix for k in stages for field, suffix in fields
             if field == "total" or k in stages[:3]]
    table.writerow(["case", "target"] + [k + "_" + side for k in names for side in ("old", "new")])
    for prefix, n in [("", 123), ("chain-", 19)]:
        a, b = [list(csv.DictReader((root / f"{prefix}{side}.csv").read_text().splitlines()))
                for side in ("old", "new")]
        assert len(a) == len(b) == n * 50
        for start in range(50 if prefix else 0, len(a), 50):
            rows = list(zip(a[start:start+50], b[start:start+50]))
            name, target = a[start]["case"], a[start]["target"]
            data = {}
            for x, y in rows:
                assert x["stage"] == y["stage"] and x["stage"] not in data
                assert all(r["case"] == name and r["target"] == target for r in (x, y))
                data[x["stage"]] = (x, y)
            table.writerow([name, target] + [r[field] for k in stages for field, _ in fields
                                           if field == "total" or k in stages[:3] for r in data[k]])
