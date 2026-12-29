"""Summarize VM-only runs, paired compilation, and validated fresh processes."""
import csv
import json
from pathlib import Path
import sys

from fresh import schedule

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent / "2026-12-28-body-storage"))
from report import change, compare, describe, reloads, timings


def cold(path):
    with path.open() as data:
        rows = [{k: (v if k in ("task", "version") else int(v))
                 for k, v in row.items()} for row in csv.DictReader(data)]
    for slot, row in zip(schedule(), rows, strict=True):
        assert slot == (row["trial"], row["task"], row["version"])
        assert row["wall_ns"] > row["compile_ns"] > 0 and row["execute_ns"] > 0
    for task in ("paths", "graphics"):
        both = [[r for r in rows if r["task"] == task and r["trial"] and r["version"] == v]
                for v in ("before", "after")]
        for metric in ("wall", "compile", "execute", "cleanup", "cpu"):
            def ms(row):
                if metric == "cpu":
                    return (row["ru_utime"] + row["ru_stime"]) / 1e3
                return row[metric + "_ns"] / 1e6
            describe(task + " fresh " + metric, *[list(map(ms, side)) for side in both], 2)
        for field in ("ru_minflt", "ru_majflt", "ru_nivcsw", "pswpin", "pswpout"):
            print(task, field, *(sum(row[field] for row in side) for side in both))


def layouts(root, versions=None):
    from layouts import VERSIONS, TASKS, order
    if versions is None:
        versions = VERSIONS
    assert versions[0] == "before" and len(set(versions)) == 4
    digests = {}
    collected = {}
    for file in ("run-0", "run-1", "heap-0"):
        entries = list(map(json.loads, (root / f"layout-{file}.jsonl").read_text().splitlines()))
        assert sorted(e["task"] for e in entries) == sorted(TASKS)
        print(file)
        for entry in entries:
            task, rows = entry["task"], entry["samples"]
            assert entry["bytes"] and entry["sha256"] == digests.setdefault(task, entry["sha256"])
            assert entry["mode"] == file.split("-")[0]
            for row, expected in zip(rows, list(order(entry["seed"], versions))[:len(rows)], strict=True):
                assert tuple(row) == expected
            if file == "heap-0":
                [row] = rows
                for v in versions:
                    print(task, v, "allocs, reallocs, bytes, peak", *row[v])
                continue
            assert len(rows) == 25
            times = {v: [s[v][0] / 1e6 for s in rows[1:]] for v in versions}
            for v in versions:
                assert min(times[v]) > 0
                collected.setdefault((task, v), []).extend(times[v])
                if v != "before":
                    describe(task + " " + v, times["before"], times[v], 4)
    print("paired layout comparison, both series")
    base, first, second, last = versions
    for task in TASKS:
        for source, v in ((base, first), (base, second), (base, last),
                          (first, second), (first, last)):
            left, right = collected[task, source], collected[task, v]
            assert len(left) == len(right) == 48
            describe(task + " " + source + " -> " + v, left, right, 4)


def report(root):
    for name in ("fast", "binary", "slim", "split", "tags", "live", "packedtag", "pair", "profile"):
        path = root / (name + ".jsonl")
        if path.exists():
            compare(path)
    if (root / "layout-run-0.jsonl").exists():
        layouts(root)
    if (root / "reload.csv").exists():
        reloads(root / "reload.csv")
    samples = {}
    for path in sorted(root.glob("times-*.jsonl")):
        entries = list(map(json.loads, path.read_text().splitlines()))
        assert {(e["task"], e["mode"]) for e in entries} == {
            (t, m) for t in ("paths", "graphics") for m in ("compile", "run")}
        for e in entries:
            key = e["task"], e["mode"]
            if key in samples:
                old = samples[key]
                assert old["sha256"] == e["sha256"] and old["bytes"] == e["bytes"]
                assert old["ns"][0]["first"] != e["ns"][0]["first"]
            samples[key] = e
        timings(path)
    path = root / "heap.jsonl"
    if path.exists():
        rows = list(map(json.loads, path.read_text().splitlines()))
        assert len(rows) == 4
        for old, new in zip(rows[::2], rows[1::2], strict=True):
            task = old["task"]
            assert task == new["task"] and old["version"] == "before" != new["version"]
            assert old["output"] == new["output"] == samples[task, "run"]["bytes"]
            print(task, "run")
            change(old, new, ("allocs", "reallocs", "bytes", "peak_growth"))
    if (root / "fresh.csv").exists():
        cold(root / "fresh.csv")


if __name__ == "__main__":
    report(Path(sys.argv[1]) if len(sys.argv) > 1 else here)
