"""Take per-worker instruction counts between the two client requests."""
from pathlib import Path
import csv
import sys

columns = sys.argv[1:]
rows = csv.writer(sys.stdout, delimiter="\t", lineterminator="\n")
rows.writerow(("version", "task", "instructions"))
for path in map(Path, columns):
    for log in sorted(path.glob("*.cg")):
        with log.open() as f:
            totals = [int(s.split()[1]) for s in f if s.startswith("totals:")]
        assert len(totals) == 1 and totals[0] > 0
        rows.writerow((path.name, log.stem, totals[0]))
