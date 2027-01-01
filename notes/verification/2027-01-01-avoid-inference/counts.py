"""Verify the changes in actual allocations, independent of time measurements."""
import csv
from pathlib import Path
import sys


def data(path):
    cases = {}
    with path.open() as f:
        for case, name, count, units in list(csv.reader(f))[1:]:
            stats = cases.setdefault(case, {})
            assert name not in stats
            stats[name] = (int(count), int(units))
    return cases


def compare(prefix, size):
    a, b = (data(Path(sys.argv[1]) / f"{prefix}{label}.csv") for label in ("control", "final"))
    assert len(a) == size and a.keys() == b.keys()
    for case, x in a.items():
        y = b[case]
        assert x["local"] == y["local"]
        for key in ("solves", "checks", "snapshots", "open", "bodies", "decisions"):
            assert x[key][0] == y[key][0], (case, key)
        delta = x["ports"][0] - y["ports"][0]
        arrows = y["direct"][0] - x["direct"][0]
        reused = y["reuse"][1] - x["reuse"][1]
        assert delta == arrows + reused and arrows >= 0, case
        assert x["emit_fields"][1] - y["emit_fields"][1] == reused
        if prefix:
            width, uses = map(int, case.removeprefix("capture").split("-"))
            assert x["local"] == (uses + 1, width * (uses + 1))
            assert arrows == delta == width * (uses + 1) + uses
            # One use has no enclosing product of multiple call results.
            assert x["ports"][0] == (
                16 * width + 22 if uses == 1
                else (7 * width + 13) * uses + 10 * width + 15
            )
    for key in ("ports", "direct", "local", "solves", "snapshots", "checks",
                "headers", "cycle_slots", "emit_fields", "reuse"):
        for rows in (a, b):
            counts, units = zip(*(values[key] for values in rows.values()))
            print(prefix, key, sum(counts), "events", sum(units), "units")
    return a, b


a, b = compare("", 43)
changes = {key: a[key]["ports"][0] - b[key]["ports"][0] for key in a}
print({k: v for k, v in changes.items() if v})
compare("captures-", 30)
