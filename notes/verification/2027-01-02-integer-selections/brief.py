"""Verify all the trial digests and summarize the short comparisons."""
import csv
from pathlib import Path
from statistics import median
import sys

reference = {}
for directory in map(Path, sys.argv[1:]):
    for case in ("math", "paper"):
        times = {"before": [], "after": []}
        for start in times:
            with (directory / f"from-{start}.csv").open() as stream:
                rows = [r for r in csv.DictReader(stream) if r["case"] == case]
            for version in times:
                runs = [r for r in rows if r["version"] == version]
                assert len(runs) > 1 and [int(r["trial"]) for r in runs] == list(range(len(runs)))
                for r in runs:
                    assert reference.setdefault(case, r["digest"]) == r["digest"]
                    if int(r["trial"]):
                        times[version].append(int(r["wall_ns"]) / int(r["calls"]) / 1e6)
        print(directory.name, case)
        for version, values in times.items():
            print(version, f"{median(values):.3f} [{min(values):.3f}, {max(values):.3f}]")
        rates = [100*(1-y/x) for x,y in zip(times["before"], times["after"], strict=True)]
        print(f"{median(rates):+.2f}%", sum(r > 0 for r in rates), "of", len(rates))
