"""Summarize per-input medians. Keep ordinary and re-linked binaries separate."""
from pathlib import Path
from statistics import geometric_mean
import sys


def ratios(folder, name, count):
    data = {}
    for line in (folder / (name + ".txt")).read_text().splitlines()[1:]:
        fields = line.split()
        if len(fields) >= 6:
            data[fields[0]] = (float(fields[3]), float(fields[-1]))
    assert len(data) == count, (folder, name, count)
    return data


def show(folder, name, data):
    wall, cpu = zip(*data.values())
    summary = [geometric_mean(wall), geometric_mean(cpu), min(wall), max(wall)]
    print(folder.relative_to(root), name, len(data), *(round(x, 4) for x in summary), sep="\t")


root = Path(sys.argv[1])
print("path", "group", "n", "wall", "cpu", "min", "max", sep="\t")
for version in ("initial", "fixed", "stride", "final"):
    parent = root / version
    side = root if version == "final" else parent
    for build in ("jit", "plain"):
        folder = parent / build
        for name, count in (("repeated", 6), ("ranges", 5)):
            show(folder, name, ratios(folder, name, count))
        for path in [folder/"forward", folder/"reverse", parent/"confirm"/build]:
            groups = [("first-balanced", 12), ("paths", 12)]
            if path.parent == folder:
                groups.extend([("cold-balanced", 26), ("warm", 26), ("daily", 16)])
                if path.name == "forward":
                    groups.append(("main", 14))
            for name, count in groups:
                show(path, name, ratios(path, name, count))
        if version != "initial":
            comp = side / "side" / build
            show(comp, "main", ratios(comp, "main", 14))
            sizes = ratios(comp, "sizes", 11)
            for name, small in (("n1-16", True), ("n17-257", False)):
                show(comp, name, {k: v for k, v in sizes.items() if (int(k[1:]) <= 16) == small})
    layout = root / "layout" if version == "initial" else side / "regroup"
    for path in sorted(layout.glob("cpu*")):
        for name, count, train in [("first-balanced", 12, "border"), ("cold-balanced", 26, "init")]:
            data = ratios(path, name, count)
            show(path, name, data)
            data.pop(train)
            show(path, name + "-held-out", data)
