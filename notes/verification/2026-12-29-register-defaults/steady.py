"""Report times in ms from two consecutive executions per version in each block."""
import csv
import sys
from pathlib import Path

from repeat import COUNT, TASKS

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "2026-12-28-paths-time"))
from summary import describe


def report(path, tasks=TASKS):
    with path.open() as src:
        rows = list(csv.DictReader(src))
    assert len(rows) == (COUNT + 2) * len(tasks)
    for task in tasks:
        all_rows = [r for r in rows if r["task"] == task]
        assert [int(r["block"]) for r in all_rows] == list(range(-2, COUNT))
        main = all_rows[2:]
        assert sorted(int(r["first"]) for r in main) == [0] * (COUNT // 2) + [1] * (COUNT // 2)
        pairs = [[(int(r[v + "_0"]) + int(r[v + "_1"])) / 2e6 for r in main]
                 for v in ("before", "after")]
        describe(task + " run", *pairs, 4)


if __name__ == "__main__":
    for arg in sys.argv[1:] or [str(Path(__file__).with_name("repeat.csv"))]:
        report(Path(arg))
