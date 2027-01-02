"""Check VM trials and PDF hashes, and compare Yuami timings within each pair."""
import csv
from pathlib import Path
from statistics import median
import sys

with (Path(sys.argv[1]) / "frames.csv").open() as f:
    rows = list(csv.DictReader(f))
assert len(rows) == 16
for case in ("tail", "stack"):
    for version in ("before", "after"):
        group = [r for r in rows if (r["case"], r["version"]) == (case, version)]
        assert [int(r["trial"]) for r in group] == list(range(4))
        for key, scale in [("eval_ns", 1e6), ("cpu_ns", 1e6), ("rss_kib", 1024)]:
            values = [int(r[key]) / scale for r in group[1:]]
            print(case, version, key, "MiB" if key == "rss_kib" else "ms",
                  f"{median(values):.2f} [{min(values):.2f}, {max(values):.2f}]")


root = Path(sys.argv[1])
hashes = {}
for directory in (root, root / "first", root / "busy", root / "second"):
    if not directory.is_dir():
        continue
    for name, key, trials in [("wall", "wall_ns", 5), ("intervals", "link_ns", 3)]:
        pairs = {}
        with (directory / (name + ".csv")).open() as f:
            for r in csv.DictReader(f):
                if r["version"] == "typst":
                    continue
                case = r["case"]
                assert hashes.setdefault(case, r["pdf_sha256"]) == r["pdf_sha256"]
                pair = pairs.setdefault((case, int(r["trial"])), {})
                assert r["version"] not in pair
                pair[r["version"]] = int(r[key])
        assert len(pairs) == 2 * (trials + 1)
        for case in ("paper", "math"):
            group = [pairs[case, n] for n in range(trials + 1)]
            assert all(p.keys() == {"before", "after"} for p in group)
            ratios = [p["after"] / p["before"] for p in group[1:]]
            print(directory.name, case, key, "paired median", f"{median(ratios):.3f}")
