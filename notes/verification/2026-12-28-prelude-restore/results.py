"""Recheck the reader orders and summarize the two thread timing runs."""
import csv
from pathlib import Path
import re
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent / "2026-12-28-paths-time"))
from summary import describe


def reader_cost(path, symbol):
    text = path.read_text()
    assert re.search("^events: Ir$", text, re.M)
    symbols = dict(re.findall(r"^c?fn=\((\d+)\) (.+)", text, re.M))
    lines = iter(text.splitlines())
    calls = cost = 0
    callee = ""
    for line in lines:
        if line.startswith("cfn=("):
            callee = symbols[line[5:].split(")")[0]]
        elif line.startswith("calls=") and callee == symbol:
            calls += int(line[6:].split()[0])
            cost += int(next(lines).split()[1])
    assert calls and cost
    return calls, cost


def profiles(root):
    for stage in ("restore", "dense", "cpu", "thread"):
        third = "room" if stage == "restore" else "dense"
        for v in ("before", "slice", third, "direct"):
            calls, cost = reader_cost(root / f"{stage}-{v}.cg", f"restore_probe::{v}::restore")
            assert calls == 231
            yield stage, v, calls, cost
    for task in ("paths", "graphics"):
        for v in ("before", "dense"):
            path = root / f"{task}-{v}.cg"
            yield task, v, *reader_cost(path, "yu_core::effect::nominal::syntax::prelude::packed::restore")


def timings(path):
    with path.open() as f:
        rows = list(csv.DictReader(f))
    variants = ["before", "slice", "dense", "direct"]
    order = [[0, 1, 3, 2], [1, 2, 0, 3], [2, 3, 1, 0], [3, 0, 2, 1]]
    assert len(rows) == 100
    for i, row in enumerate(rows):
        sample, position = divmod(i, 4)
        index = position if not sample else order[(sample - 1) % 4][position]
        assert (int(row["sample"]), int(row["position"]), row["variant"]) == (
            sample, position, variants[index])
    for key in ("ns", "cpu_ns"):
        series = [[int(r[key]) / 1e6 for r in rows[4:] if r["variant"] == v] for v in variants]
        for name, times in zip(variants[1:], series[1:], strict=True):
            describe(f"{path.stem} {key} {name}", series[0], times, 4)


if __name__ == "__main__":
    root = Path(sys.argv[1])
    if (root / "restore-before.cg").exists():
        with (root / "ir.csv").open("w") as f:
            writer = csv.writer(f, lineterminator="\n")
            writer.writerow(["stage", "variant", "calls", "ir"])
            writer.writerows(profiles(root))
    print((root / "ir.csv").read_text())
    for run in ("scheduled", "thread"):
        timings(root / f"{run}.csv")
