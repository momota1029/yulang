"""Summarize the compiler, the VM, and the whole process separately."""
import csv
import json
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent / "2026-12-28-paths-time"))
from summary import describe


def change(a, b, keys):
    for key in keys:
        if key in a and key in b:
            x, y = int(a[key]), int(b[key])
            print(f"  {key}: {x:,} → {y:,} ({100 * (y / x - 1):+.2f}%)")


allocations = ("allocs", "reallocs", "requested_bytes", "peak_growth", "retained_growth")


def reloads(path):
    print(path.name)
    with path.open() as f:
        data = {(r["task"], r["version"]): r for r in csv.DictReader(f)}
    for task in ("paths", "graphics"):
        a, b = data[task, "before"], data[task, "after"]
        assert a["input_bytes"] == b["input_bytes"]
        print(task, a["input_bytes"], "bytes")
        change(a, b, allocations)


def compare(path):
    rows = map(json.loads, path.read_text().splitlines())
    print(path.name)
    for a in rows:
        b = next(rows)
        assert a["task"] == b["task"]
        assert (a["version"], b["version"]) == ("before", "after")
        assert a.get("pdf_sha256") == b.get("pdf_sha256")
        assert a["control_words"] == b["control_words"]
        print(a["task"], a["control_words"], "words")
        change(a, b, ("finish_ir", "body_ir", "compile_ir", "stages_ir", "execute_ir", "total_ir") + allocations)


def timings(path):
    print(path.name)
    for entry in map(json.loads, path.read_text().splitlines()):
        stages = ("compile", "drop") if entry["mode"] == "compile" else ("run",)
        rows = entry["ns"]
        assert [r["sample"] for r in rows] == list(range(25))
        assert all({a["first"], b["first"]} == {"before", "after"} for a, b in zip(rows, rows[1:]))

        def pairs(metric):
            return [[metric(row[v]) / 1e6 for row in rows[1:]] for v in ("before", "after")]

        for i, name in enumerate(stages):
            describe(entry["task"] + " " + name, *pairs(lambda t: t[i]), 2)
        if len(stages) == 2:
            describe(entry["task"] + " compile + drop", *pairs(sum), 2)


if __name__ == "__main__":
    directory = Path(sys.argv[1]) if len(sys.argv) > 1 else here
    for name in ("table", "profile", "integrated"):
        path = directory / (name + ".jsonl")
        if path.exists():
            compare(path)
    if (directory / "reload.csv").exists():
        reloads(directory / "reload.csv")
    samples = {}
    for path in sorted(directory.glob("times*.jsonl")):
        entries = list(map(json.loads, path.read_text().splitlines()))
        assert len(entries) == 4
        for entry in entries:
            key = entry["task"], entry["mode"]
            if key in samples:
                old = samples[key]
                assert old["sha256"] == entry["sha256"]
                assert old["ns"][0]["first"] != entry["ns"][0]["first"]
            samples[key] = entry
        timings(path)
