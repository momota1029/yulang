"""Remove the sole input with a fall in solve_in count from the fixed 43."""
import csv
import json
from pathlib import Path
from statistics import median
import sys

root = Path(sys.argv[1])
with (root / "counts.csv").open() as f:
    total = [r for r in csv.DictReader(f) if r["cut"] == "total"][:43]
    changed = [r["case"] for r in total if r["bodies_new"] != r["bodies_old"]]
    assert changed == ["regression"], changed

rows = [json.loads(line) for line in (root / (sys.argv[2] if len(sys.argv) > 2 else "paired.jsonl")).read_text().splitlines()]
cases = list(dict.fromkeys(r["case"] for r in rows))[:20]
assert len(cases) == 20 and cases[1] == "regression"
for metric in ("entry_ns", "cpu_ns"):
    observations = []
    for side in ("baseline", "candidate"):
        values = []
        for i in range(1, 1 + max(r["sample"] for r in rows)):
            sample = [r for r in rows if r["build"] == side and r["sample"] == i
                      and r["case"] in cases and r["case"] not in changed]
            assert len(sample) == 19
            values.append(sum(r[metric] / r["count"] for r in sample) / 1e6)
        observations.append(values)
    ratios = [100 * (new / old - 1) for old, new in zip(*observations)]
    print(metric, [(median(xs), min(xs), max(xs)) for xs in observations + [ratios]])
