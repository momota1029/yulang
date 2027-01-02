"""Check the extra 32-equation runs against the initial digests and pair by trial."""
import csv
from pathlib import Path
from statistics import median
import sys

root = Path(sys.argv[1])


def read(name):
    with (root / (name + ".csv")).open() as f:
        return [r for r in csv.DictReader(f) if r["case"] == "math"]


pdf, = {r["pdf_sha256"] for r in read("wall") if r["version"] != "typst"}
digest, = {r["digest"] for r in read("pilot")}
cli = read("again")
workers = read("math-before") + read("math-after")
assert len(cli) == 12 and len(workers) == 644
assert all(r["cache_bytes"] == "0" and (r["version"] == "typst" or r["pdf_sha256"] == pdf) for r in cli)
assert all(r["calls"] == "1" and r["digest"] == digest for r in workers)
for group, rows in (("cli", cli), ("writer", workers)):
    for metric in ("wall_ns", "cpu_ns"):
        data = {}
        for r in rows:
            if int(r["trial"]) > 0:
                data.setdefault(r["version"], []).append((r["trial"], int(r[metric]) / 1e6))
        a, b = data["before"], data["after"]
        assert [i for i, _ in a] == [i for i, _ in b]
        for version, pairs in sorted(data.items()):
            xs = [x for _, x in pairs]
            print(group, metric, version, f"{median(xs):.3f} [{min(xs):.3f}, {max(xs):.3f}]")
        rates = [100 * (1 - y / x) for (_, x), (_, y) in zip(a, b, strict=True)]
        print(group, metric, f"{median(rates):+.2f}%", sum(r > 0 for r in rates), "of", len(rates))
