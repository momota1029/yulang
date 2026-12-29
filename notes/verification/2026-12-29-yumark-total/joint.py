"""Check the warm series and the balanced fresh-process comparisons."""
import csv
import json
from pathlib import Path
import sys

from pages import OPTIONS, TASKS, VERSIONS, schedule
from results import describe, report


def pooled(root):
    series = [list(map(json.loads, (root / f"times-{i}.jsonl").read_text().splitlines()))
              for i in (0, 1)]
    for task in TASKS:
        for mode in ("compile", "run"):
            old, new = [], []
            for batch in series:
                [data] = [e for e in batch if e["task"] == task and e["mode"] == mode]
                assert len(data["ns"]) == 25
                rows = data["ns"][1:]
                old.extend(r["before"][0] / 1e6 for r in rows)
                new.extend(r["after"][0] / 1e6 for r in rows)
            describe(task + " " + mode, old, new, 2)


def pages(path):
    with path.open() as file:
        rows = list(csv.DictReader(file))
    for row, (i, task, opt, v) in zip(rows, schedule(), strict=True):
        assert (int(row["trial"]), row["task"], row["pages"], row["version"]) == (i, task, opt, v)
        assert int(row["wall_ns"]) > int(row["compile_ns"]) > 0
        assert int(row["execute_ns"]) > 0

    def data(task, opt, version, key):
        scale = 1e6 if key.endswith("_ns") else 1e3
        result = [int(row[key]) / scale for row in rows
                  if row["trial"] != "0" and row["task"] == task and row["pages"] == opt
                  and row["version"] == version]
        assert len(result) == 24
        return result

    print("balanced fresh processes")
    for task in TASKS:
        for opt in OPTIONS:
            for key in ("wall_ns", "compile_ns", "execute_ns", "ru_utime", "ru_stime"):
                label = f"{task} {opt} {key}"
                describe(label, *[data(task, opt, v, key) for v in VERSIONS], 4)
        for v in VERSIONS:
            for key in ("wall_ns", "ru_stime"):
                label = f"{task} {v} default to no_thp {key}"
                describe(label, *[data(task, opt, v, key) for opt in OPTIONS], 4)


if __name__ == "__main__":
    root = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parent
    report(root)
    pooled(root)
    pages(root / "pages.csv")
