"""Summarize the paired runs, separating unconditional appends from controls."""
from pathlib import Path
from statistics import geometric_mean
import sys


def rows(path):
    for line in path.read_text().splitlines()[1:]:
        fields = line.split()
        if len(fields) >= 6:
            yield fields[0], [float(x) for x in fields[1:]]


def mean(path, n, column=2):
    samples = dict(rows(path))
    assert len(samples) == n
    return geometric_mean(xs[column] for xs in samples.values())


root = Path(sys.argv[1])
print("suite", "geomean10", "cpu_geomean10", "min10", "max10", "queue", "reply",
      "feedback", "conditional", sep="\t")
files = sorted(f for folder in ["controls", "layout", "second"]
               for f in (root / folder).glob("*.txt"))
assert len(files) == 16
for file in files:
    table = dict(rows(file))
    conditional = table.pop("conditional")[2]
    assert len(table) == 10
    values = [xs[2] for xs in table.values()]
    ratios = [geometric_mean(values), geometric_mean(xs[-1] for xs in table.values()),
              min(values), max(values), table["queue"][2], table["reply"][2],
              table["feedback"][2], conditional]
    print(file.relative_to(root).with_suffix(""), *(f"{x:.4f}" for x in ratios), sep="\t")

print("short12", "first", "first_cpu", "warm", "warm_cpu", sep="\t")
for mode in ("plain", "jit"):
    for folder in (root / mode / "forward", root / mode / "reverse", root / "confirm" / mode):
        ratios = [mean(folder / file, 12, col)
                  for file in ["first-balanced.txt", "paths.txt"] for col in (2, -1)]
        print(folder.relative_to(root), *(f"{x:.4f}" for x in ratios), sep="\t")
