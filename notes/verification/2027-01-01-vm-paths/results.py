"""Geometric mean of the per-input median speed ratios."""
from pathlib import Path
from statistics import geometric_mean
import sys

root = Path(sys.argv[1]) / "timing"
print("comparison", "group", "cases", "wall", "cpu", "min", "max", "held_out", sep="\t")
for folder in sorted(root.iterdir()):
    for line in (folder / "meter.tsv").read_text().splitlines():
        group, _, status = line.split()
        assert int(status) == 0
        data = (folder / (group + ".txt")).read_text().splitlines()[1:]
        rows = [line.split() for line in data if len(line.split()) >= 9]
        assert len(rows) == dict(first=12, direct=12, main=14, cold=26, paths=12,
                                 warm=26, daily=16, repeated=6, cli=6)[group]
        wall = [float(row[3]) for row in rows]
        cpu = [float(row[-1]) for row in rows]
        held = [float(row[3]) for row in rows if row[0] not in ("border", "init")]
        print(folder.name, group, len(rows),
              *(round(x, 4) for x in (geometric_mean(wall), geometric_mean(cpu),
                                      min(wall), max(wall), geometric_mean(held))), sep="\t")
