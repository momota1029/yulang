"""Compare elapsed and CPU ratios without pooling input sets or processors."""
from pathlib import Path
from statistics import geometric_mean
import sys


def report(folder, name, count):
    lines = [line.split() for line in (folder / (name + ".txt")).read_text().splitlines()]
    header = lines[0]
    rows = [row for row in lines[1:] if len(row) == len(header)]
    assert len(rows) == count == len({row[0] for row in rows}), folder
    return [format(geometric_mean(float(row[header.index(key)]) for row in rows), ".4f")
            for key in ("speedup", "cpu_speedup")]


root = Path(sys.argv[1])
sizes = {"first-balanced": 12, "cold-balanced": 26, "main": 14, "paths": 12,
         "warm": 26, "daily": 16, "ranges": 5}
print("mode", "suite", "pass", "elapsed", "cpu", "cases", sep="\t")
for mode in ("jit", "plain"):
    for name, count in sizes.items():
        passes = {"forward": root / mode / "forward",
                  "reverse": root / mode / "reverse",
                  "confirm": root / "confirm" / mode,
                  "previous": root / "previous" / mode / "forward"}
        if name == "ranges":
            passes = {"forward": root / mode}
        if name == "main":
            del passes["reverse"]
        if name in {"cold-balanced", "paths"}:
            del passes["confirm"]
        for label, folder in passes.items():
            print(mode, name, label, *report(folder, name, count), count, sep="\t")
