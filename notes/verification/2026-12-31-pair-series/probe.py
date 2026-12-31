"""Summarize first calls and the separate 64 KiB control."""
from pathlib import Path
import csv
from statistics import median
import sys

folder = Path(sys.argv[1])
print("build case pre field median_us min_us max_us")
for build in sys.argv[2:]:
    data = []
    for i in (1, 2, 3):
        with (folder / f"{build}-{i}.csv").open() as f:
            samples = list(csv.DictReader(f))
        assert len(samples) == 42
        data.append(samples)
    for name in ("linear", "produce", "scan"):
        for pre in ("0", "1"):
            times = {}
            for samples in data:
                rows = [r for r in samples if r["case"] == name and r["pre"] == pre]
                assert list(map(int, (r["sample"] for r in rows))) == list(range(7))
                for k in ("reserve_ns", "touch_ns", "write_ns", "run_ns"):
                    values = [int(r[k]) for r in rows]
                    if pre == "0" and k != "run_ns":
                        assert max(values) == 0
                        continue
                    times.setdefault(k, []).append(median(values) / 1000)
            for k, v in times.items():
                print(build, name, pre, k, median(v), min(v), max(v))
