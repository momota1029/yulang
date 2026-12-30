"""Within each session, compare medians taken in alternating order."""
import csv
from pathlib import Path
from statistics import median, geometric_mean
import sys


def report(root):
    files = [root / ("interleave" + suffix + ".csv") for suffix in ("", "-2", "-3", "-4")]
    runs = []
    for path in files:
        with path.open() as f:
            runs.append(list(csv.DictReader(f)))
    names = sorted({r["case"] for r in runs[0]})
    assert len(names) == 16
    print("engine case session1 session2 session3 session4 median")
    for old, new in (("base", "plain"), ("before", "jit")):
        ratios = []
        for name in names:
            sessions = []
            for rows in runs:
                a, b = [[float(r["ns"]) for r in rows if r["case"] == name and r["engine"] == tag]
                        for tag in (old, new)]
                assert len(a) == len(b) == 8
                sessions.append(median(b) / median(a))
            ratios.append(sessions)
            print(new, name, *(round(x, 5) for x in sessions), round(median(sessions), 5))
        xs = [geometric_mean(col) for col in zip(*ratios)]
        print(new, "geomean", *(round(x, 5) for x in xs), round(median(xs), 5))


if __name__ == "__main__":
    report(Path(sys.argv[1]))
