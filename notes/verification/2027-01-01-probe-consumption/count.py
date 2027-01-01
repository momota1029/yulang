"""Keep all comparisons aligned by case, entry target and event."""
import csv
from pathlib import Path
import sys

root, out = map(Path, sys.argv[1:])
events = [("bodies", "total"), ("decisions", "total"), ("snapshots", "total"),
          ("snapshots", "total_units"), ("checks", "total"), ("open", "total")]
labels = ["bodies", "decisions", "snapshots", "snapshot_ports", "checks", "open"]


def collect(prefix, name, sides, size):
    reports = [list(csv.DictReader((root / f"{prefix}{s}.csv").read_text().splitlines())) for s in sides]
    assert all(len(report) == size * 50 for report in reports)
    with (out / name).open("w") as stream:
        table = csv.writer(stream, lineterminator="\n")
        table.writerow(["case", "target", *(f"{tag}_{s}" for tag in labels for s in sides)])
        for i in range(0, len(reports[0]), 50):
            case, target = (reports[0][i][k] for k in ("case", "target"))
            by_stage = {}
            for rows in zip(*(report[i:i+50] for report in reports), strict=True):
                tag = rows[0]["stage"]
                assert tag not in by_stage
                assert all([r["case"], r["target"], r["stage"]] == [case, target, tag] for r in rows)
                by_stage[tag] = rows
            table.writerow([case, target, *(r[column] for tag, column in events for r in by_stage[tag])])


collect("", "counts.csv", ["old", "fields", "replay", "new"], 123)
collect("trials-", "trials.csv", ["old", "replay", "new"], 6)
