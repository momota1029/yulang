"""Compare the production walk sizes and the separate allocation probes."""
import csv
import sys
from collections import Counter
from pathlib import Path


def load(path):
    rows = {}
    with path.open() as f:
        for r in csv.DictReader(f):
            row = rows.setdefault(r["case"], {})
            stage = r["stage"]
            assert stage not in row
            row[stage] = int(r["events"]), int(r["units"])
    return rows


def totals(rows, names):
    return Counter({key: sum(rows[name][key][0] for name in names)
                    for key in next(iter(rows.values()))})


def compare(folder):
    old, new = [load(folder / (label + ".csv")) for label in ("control", "final")]
    assert old.keys() == new.keys() and len(old) == 43 + 8 * 7
    ordinary = list(old)[:43]
    assert ordinary == list(new)[:43]
    for name, counts in old.items():
        for k, pair in counts.items():
            if k not in {"sparse", "bodies_read", "read_nodes", "ancestor", "member"}:
                assert new[name][k] == pair, (name, k, pair, new[name][k])
        assert counts["bodies_read"][0] >= new[name]["bodies_read"][0]
        assert counts["sparse"][0] >= new[name]["sparse"][0]
    for label, names in [("ordinary", ordinary), ("extra", list(old)[43:])]:
        for data in (old, new):
            numbers = totals(data, names)
            print(label, {stage: n for stage, n in numbers.items()
                          if stage in {"sparse", "ancestor", "member", "bodies_read", "read_nodes",
                                       "reuse", "branches", "leaves", "candidates", "saved"}})
        print("reuse units", sum(new[n]["reuse"][1] for n in names))
        for stage in ("sparse", "read_nodes"):
            print(stage, Counter((old[n][stage][0] > new[n][stage][0]) -
                                 (old[n][stage][0] < new[n][stage][0]) for n in names))
    print("case old new reuse leaves candidates ancestors")
    for n in sorted(set(old) - set(ordinary)):
        a, b = old[n], new[n]
        print(n, a["read_nodes"][0], b["read_nodes"][0], b["reuse"][0],
              b["leaves"][0], b["candidates"][0], a["ancestor"][0]+a["member"][0])
    a, b = [load(folder / f"alloc-{label}.csv") for label in ("control", "final")]
    assert a.keys() == b.keys() == set(ordinary)
    for i in (0, 1):
        diffs = {n: b[n]["alloc"][i] - a[n]["alloc"][i] for n in a}
        before = sum(row["alloc"][i] for row in a.values())
        delta = sum(diffs.values())
        print("alloc", i, before, before + delta, delta, 100 * delta / before,
              Counter((x > 0)-(x < 0) for x in diffs.values()))
        print("largest increases", sorted(diffs.items(), key=lambda kv: -kv[1])[:4])


if __name__ == "__main__":
    compare(Path(sys.argv[1]))
