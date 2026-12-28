"""Regenerate allocations, output consistency checks and paired timing results."""
from pathlib import Path
import sys
import json

from pair import schedule, TASKS, VERSIONS

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent / "2026-12-28-paths-time"))
from summary import describe


def read(directory, name):
    mode, seed = name.split("-")
    rows = list(map(json.loads, (directory / (name + ".jsonl")).read_text().splitlines()))
    assert len(rows) == 2 and {r["task"] for r in rows} == set(TASKS)
    for entry in rows:
        assert entry["mode"] == mode
        assert entry["start"] == (TASKS.index(entry["task"]) + int(seed)) % 2
        for slot, row in zip(schedule(mode), entry["rows"], strict=True):
            assert (row["phase"], row["sample"]) == slot
            expected = VERSIONS[(entry["start"] + row["sample"]) % 2]
            assert next(v for v in row if v in VERSIONS) == expected
            assert all(len(row[v]) == (5 if mode == "heap" else 1) for v in VERSIONS)
        canvas = entry["canvas"]
        assert canvas["first"] == canvas["undo"] != canvas["edit"]
        assert canvas["reveal"] != canvas["first"]
    return {e["task"]: e for e in rows}


def report(directory):
    heap = read(directory, "heap-0")
    times = [read(directory, f"time-{i}") for i in range(2)]
    for task in TASKS:
        print(task, "allocs/reallocs/requested/peak growth/retained growth")
        for row in heap[task]["rows"]:
            print(row["phase"], row["before"], "->", row["after"])
        for phase in ("open", "edit", "undo"):
            pairs = []
            for i, data in enumerate(times):
                assert heap[task]["canvas"] == data[task]["canvas"]
                rows = [r for r in data[task]["rows"] if r["phase"] == phase and r["sample"]]
                assert len(rows) == 24
                pairs.extend(rows)
                compare(f"{task} {phase} {i}", rows)
            compare(f"{task} {phase} pooled", pairs)


def compare(label, rows):
    ms = [[r[v][0] / 1e6 for r in rows] for v in VERSIONS]
    describe(label, *ms, 2)


if __name__ == "__main__":
    report(Path(sys.argv[1]) if len(sys.argv) > 1 else here)
