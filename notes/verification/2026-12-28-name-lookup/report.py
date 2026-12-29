"""Check paired outputs, then replay dynamic instruction and elapsed-time summaries."""
import csv
import json
from pathlib import Path
from statistics import median
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "2026-12-28-paths-time"))
from summary import describe, span

root = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).parent


def rows(name):
    with (root / name).open() as f:
        return list(csv.DictReader(f))


def check_profiles(data, examples, tasks):
    profiles = list(map(json.loads, (root / data).read_text().splitlines()))
    manuscripts = rows(examples)
    by_name = {m["task"]: m for m in manuscripts}
    assert len(by_name) == len(manuscripts) == 18
    print(data, "manuscripts", len(by_name))
    for kind in ("image", "pdf"):
        assert all(len(m[kind + "_sha256"]) == 64 for m in manuscripts)
        print(kind, "bytes", sum(int(m[kind + "_bytes"]) for m in manuscripts))
    assert len(profiles) == 2 * len(tasks)
    for task in tasks:
        a, b = [r for r in profiles if r["task"] == task]
        assert (a["version"], b["version"]) == ("before", "after")
        same = ["retained_growth", "control_words"]
        if task in ("paths", "graphics"):
            same.extend(["image_sha256", "html_sha256", "pdf_sha256"])
        assert all(a[k] == b[k] for k in same), task
        if task in ("paths", "graphics"):
            assert a["execute_calls"] == b["execute_calls"] == 1
            for k in ("image_sha256", "pdf_sha256"):
                assert a[k] == by_name[task][k]
        print(task)
        for k in ("compile_ir", "link_ir", "body_ir", "execute_ir", "total_ir",
                  "lookup_calls", "member_ir", "env_ir",
                  "allocs", "reallocs", "requested_bytes", "peak_growth"):
            if a.get(k):
                print(f'  {k} {a[k]} → {b[k]}  {100 * (b[k] / a[k] - 1):+.3f}%')


def compare(samples, versions, runs, count, fields, block):
    by_pair = {}
    for r in samples:
        pair = by_pair.setdefault((int(r.get("run", 1)), int(r["trial"])), {})
        assert r["version"] not in pair
        pair[r["version"]] = r
    assert set(by_pair) == {(i, j) for i in range(1, runs + 1) for j in range(count + 1)}
    for (i, j), pair in by_pair.items():
        assert tuple(pair) == (versions if j % 2 else versions[::-1])
        for k in ("words", "literals"):
            assert len({r.get(k) for r in pair.values()}) == 1
    pairs = [by_pair[k] for k in sorted(by_pair) if k[1]]
    for field in fields:
        scale = 1e6 if field.endswith("_ns") else 1e3
        a, b = [[int(p[v][field]) / scale for p in pairs] for v in versions]
        if min(a) > 0:
            describe(field, a, b, block)
        else:
            print(field, span(a), "→", span(b), "paired median", median(y - x for x, y in zip(a, b)))
        if field in ("compile_ns", "wall_ns"):
            for start, version in enumerate(versions):
                describe("  first " + version, a[start::2], b[start::2])


check_profiles("profile.jsonl", "examples.csv",
               "paths graphics flat linked mixed records many shadow idle crowded local7 prefix7".split())
if (root / "integrated.jsonl").exists():
    check_profiles("integrated.jsonl", "examples.csv", ["paths", "graphics"])

for file, runs in (("combined.csv", 1), ("combined-no-thp.csv", 1), ("combined-retain.csv", 4)):
    data = rows(file)
    assert len(data) == 100 * runs
    for task in ("paths", "graphics"):
        group = [r for r in data if r["task"] == task]
        print(file, task, "ms", "major faults", sum(int(r["majflt"]) for r in group))
        compare(group, ("before", "stages"), runs, 24,
                ("compile_ns", "user_us", "system_us"), 24 if runs > 1 else 2)
        if runs > 1:
            for i in range(1, runs + 1):
                times = [[int(r["compile_ns"]) / 1e6 for r in group
                          if int(r["run"]) == i and int(r["trial"]) and r["version"] == v]
                         for v in ("before", "stages")]
                describe(f"  run {i}", *times)

data = rows("fresh.csv")
assert all(r["kind"] == "pdf" and r["setting"] == "default" for r in data)
print("fresh.csv paths ms", "major faults", sum(int(r["ru_majflt"]) for r in data))
compare(data, ("before", "after"), 1, 16, ("compile_ns", "wall_ns", "ru_utime", "ru_stime"), 2)
