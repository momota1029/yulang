"""Verify outputs and replay paired time summaries from the retained observations."""
import csv
import json
from pathlib import Path
from statistics import median
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "2026-12-28-paths-time"))
from record import check
from summary import describe, span

root = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).parent
profiles = list(map(json.loads, (root / "profile.jsonl").read_text().splitlines()))
tasks = ("paths", "graphics", "single", "records", "calls", "unique", "nested", "nestedrows")
assert len(profiles) == 2 * len(tasks)
for task in tasks:
    a, b = [p for p in profiles if p["task"] == task]
    assert (a["version"], b["version"]) == ("base", "scoped")
    equal = ["control_words", "retained_growth"]
    if task in ("paths", "graphics"):
        equal += ["columns_calls", "check_calls", "image_sha256", "pdf_sha256", "html_sha256"]
    elif task in ("single", "records", "calls"):
        equal += ["allocs", "reallocs", "requested_bytes", "peak_growth"]
    for key in equal:
        assert a[key] == b[key], (task, key)
    print(task)
    for k in ("compile_ir", "columns_ir", "check_ir", "scope_calls", "structure_calls", "named_calls",
              "allocs", "reallocs", "requested_bytes", "peak_growth"):
        if k in a:
            print(f'  {k} {a[k]} → {b[k]}  {100 * (b[k] / a[k] - 1):+.3f}%')


def compare(rows, versions, count, block, fields):
    by_key = {(int(r["trial"]), r["version"]): r for r in rows}
    assert len(by_key) == len(rows) == 2 * (count + 1)
    for field in fields:
        scale = 1e6 if field.endswith("_ns") else 1e3
        a, b = [[int(by_key[i, v][field]) / scale for i in range(1, count + 1)] for v in versions]
        # Some systems report zero system time for a short interval. Avoid
        # resampling a group whose reference median could vanish.
        if min(a) > 0:
            describe(field, a, b, block)
        else:
            print(field, span(a), "→", span(b), "median paired Δ", median(y-x for x, y in zip(a, b)))
        if field == "compile_ns":
            for first in versions:
                pairs = [(x, y) for i, (x, y) in enumerate(zip(a, b), 1)
                         if next(r["version"] for r in rows if int(r["trial"]) == i) == first]
                describe("  first " + first, *zip(*pairs))


def combined(file, runs=1):
    with (root / file).open() as f:
        data = list(csv.DictReader(f))
    assert len(data) == 100 * runs
    measured = [r for r in data if int(r["trial"])]
    print(file, "minor faults", span([int(r["minflt"]) for r in measured]),
          "major faults", sum(int(r["majflt"]) for r in measured),
          "system ms", span([int(r["system_us"]) / 1e3 for r in measured]))
    for task in ("paths", "graphics"):
        rows = [r for r in data if r["task"] == task]
        expected = [(run, i, v) for run in range(1, runs + 1) for i in range(25) for v in (
            ("before", "stages") if i % 2 else ("stages", "before"))]
        assert [(int(r.get("run", 1)), int(r["trial"]), r["version"]) for r in rows] == expected
        assert len({(r["words"], r["literals"]) for r in rows}) == 1
        assert int(rows[0]["words"]) == next(p["control_words"] for p in profiles if p["task"] == task)
        print(file, task, "ms")
        if runs > 1:
            # Keep one warm-up pair for compare(). It omits trial 0.
            pooled = rows[:2]
            for run in range(1, runs + 1):
                group = [r for r in rows if int(r["run"]) == run and int(r["trial"])]
                times = [[int(r["compile_ns"]) / 1e6 for r in group if r["version"] == v]
                         for v in ("before", "stages")]
                describe("  run " + str(run), *times)
                pooled.extend(dict(r, trial=(run-1)*24 + int(r["trial"])) for r in group)
            rows = pooled
        compare(rows, ("before", "stages"), 24 * runs, 24 if runs > 1 else 2,
                ("compile_ns", "user_us", "system_us"))


combined("combined.csv")
combined("combined-no-thp.csv")
combined("combined-retain.csv", 4)
with (root / "fresh.csv").open() as f:
    data = [{k: v if k in ("version", "setting", "kind") else int(v) for k, v in r.items()}
            for r in csv.DictReader(f)]
check("holdout", data)
for setting in ("default", "no_thp"):
    print("fresh.csv paths", setting, "ms")
    group = [r for r in data if r["setting"] == setting]
    compare(group, ("before", "after"), 32, 4,
            ("compile_ns", "wall_ns", "ru_utime", "ru_stime"))
    for version in ("before", "after"):
        main = [r for r in group if r["version"] == version and r["trial"]]
        busy = [100 * r["cpu9_busy"] / r["cpu9_total"] for r in main if r["cpu9_total"]]
        print(version, "CPU 9 busy %", span(busy), "samples", len(busy),
              "major faults", sum(r["ru_majflt"] for r in main))
for version in ("before", "after"):
    print("fresh.csv paths", version, "default → no_thp, ms")
    for field in ("compile_ns", "wall_ns"):
        times = [[r[field] / 1e6 for r in data if r["trial"] and r["setting"] == setting
                  and r["version"] == version] for setting in ("default", "no_thp")]
        describe(field, *times, 4)
