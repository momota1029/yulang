"""Validate each trial, then report medians and full ranges, excluding trial zero."""
import csv
from collections import defaultdict
from pathlib import Path
from statistics import median
import sys

out = Path(sys.argv[1])
hashes = {}
columns = {}


def read(name):
    with (out / (name + ".csv")).open() as f:
        return list(csv.DictReader(f))


records = read("records" if (out / "records.csv").is_file() else "../records")
assert len(records) == 6
for r in records:
    for field in ("bytes", "sha256"):
        assert r["before_" + field] == r["after_" + field], r


def report(name, trials, versions):
    groups = defaultdict(list)
    all_rows = read(name)
    for r in all_rows:
        case = r["case"]
        if r["version"] != "typst":
            assert hashes.setdefault(case, r["pdf_sha256"]) == r["pdf_sha256"]
        assert int(r.get("cache_bytes", 0)) == 0
        if "steps" in r:
            counts = int(r["steps"]), int(r["events"])
            assert columns.setdefault(case, counts) == counts
            if r["version"] == "after":
                assert counts == (int(r["step_capacity"]), int(r["event_capacity"]))
        groups[case, r["version"]].append(r)
    assert set(groups) == {(c, v) for c in ("paper", "math") for v in versions}
    metrics = [k for k in all_rows[0] if k.endswith("_ns") or k == "rss_kib"]
    print(name, len(all_rows), "runs", " / ".join(metrics), "in ms, RSS in MiB")
    for (case, version), rows in sorted(groups.items()):
        assert [int(r["trial"]) for r in rows] == list(range(trials + 1))
        stats = []
        for k in metrics:
            values = [int(r[k]) / (1024 if k == "rss_kib" else 1e6) for r in rows[1:]]
            stats.append(f"{median(values):.2f} [{min(values):.2f}, {max(values):.2f}]")
        print(case, version, " / ".join(stats))
    for case in ("paper", "math"):
        for k in metrics:
            old, new = (groups[case, v][1:] for v in ("before", "after"))
            print(case, k, sum(int(a[k]) < int(b[k]) for b, a in zip(old, new)), "lower")


report("wall", 5, ("before", "after", "typst"))
report("intervals", 3, ("before", "after"))
