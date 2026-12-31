"""Keep the slow higher-order tail case separate from the other comparisons."""
import csv
from pathlib import Path
from statistics import geometric_mean, median
import sys

folder = Path(sys.argv[1])
for suite in ("pairs", "daily"):
    path = folder / (suite + ".csv")
    if suite == "daily" and not path.exists():
        continue
    with path.open() as f:
        rows = list(csv.DictReader(f))
    names = sorted({r["case"] for r in rows})
    assert len(names) == (15 if suite == "pairs" else 16)
    assert len(rows) == len(names) * 2 * 3 * 7

    def samples(case, session, engine):
        data = [r for r in rows if r["engine"] == engine and r["case"] == case
                and int(r["session"]) == session]
        assert [int(r["group"]) for r in data] == list(range(-1, 6))
        return (int(data[0]["first_ns"]), median(float(r["median_ns"]) for r in data[1:]),
                sum(int(r["total_ns"]) for r in data))

    for title, cases in [(suite, names)] + (
            [("except_tail", [n for n in names if n != "tail"])] if "tail" in names else []):
        values = [[(samples(n, j, "base"), samples(n, j, "jit")) for n in cases] for j in range(3)]
        print(title, len(cases))
        for i, key in enumerate(("first", "warm", "total")):
            ratios = [geometric_mean(a[i] / b[i] for a, b in pairs) for pairs in values]
            faster = sum(median(a[i] for a, _ in runs) > median(b[i] for _, b in runs)
                         for runs in zip(*values))
            print(key, "median/min/max", *(round(v, 6) for v in
                  (median(ratios), min(ratios), max(ratios))), "faster", faster)
