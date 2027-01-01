"""Per-file changes on one alphabetical pass through examples/stats."""
import json
from pathlib import Path
from statistics import median
import sys

data = [json.loads(line) for line in Path(sys.argv[1]).read_text().splitlines()]
assert len(data) == 144 and len({row["cpu"] for row in data}) == 1
assert all(r["sample"] == 0 and r["count"] == 1 and 0 < r["entry_ns"] <= r["cpu_ns"]
           for r in data)
files = [p.stem for p in sorted(Path("examples/stats").glob("*.yu"))]
assert len(files) == 72
for metric in ("entry_ns", "cpu_ns"):
    times = []
    for build in ("baseline", "candidate"):
        rows = [r for r in data if r["build"] == build]
        assert [r["case"] for r in rows] == files
        times.append([r[metric] / 1e6 for r in rows])
    old, new = times
    delta = [100 * (y / x - 1) for x, y in zip(old, new)]
    print(metric, sum(old), sum(new), 100 * (sum(new) / sum(old) - 1))
    print("per file", median(delta), min(delta), max(delta), "faster", sum(x < 0 for x in delta))
    by_change = sorted(zip(delta, files))
    print("largest changes", by_change[:4], by_change[-4:])
