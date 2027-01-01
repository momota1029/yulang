"""Check deterministic work counts, including the two independent size axes."""
import csv
import sys
from pathlib import Path

root = Path(sys.argv[1])


def read(label):
    data = {}
    with (root / f"{label}.csv").open() as f:
        for case, event, count, units in list(csv.reader(f))[1:]:
            rows = data.setdefault(case, {})
            assert event not in rows, (label, case, event)
            rows[event] = int(count), int(units)
    return data


def compare(prefix, n):
    old = read(prefix + "control")
    new = read(prefix + "final")
    assert len(old) == n and old.keys() == new.keys()
    for case, a in old.items():
        b = new[case]
        for name in ("solves", "checks", "snapshots", "signature", "open", "forest"):
            assert a[name][0] == b[name][0], (case, name)
        saved = b["reuse"][1]
        assert a["ports"][0] - b["ports"][0] == saved, case
        assert a["emit_fields"][1] - b["emit_fields"][1] == saved, case
        assert b["scan_fields"][1] <= a["scan_fields"][1], case
        if prefix == "forward-":
            assert a["ports"] == (12, 12) and b["ports"] == (10, 10)
        if prefix == "paths-":
            k, d = map(int, case.removeprefix("route").split("-"))
            assert a["ports"][0] == 2*k*d + 4*k + 2*d + 10
            assert a["emit_fields"][1] == (2*d + 1)*k
            assert a["scan_fields"][1] == (2*d + 2)*k
            assert b["ports"][0] == (4 + (d > 0))*k + 2*d + 10
            assert b["emit_fields"][1] == (1 + (d > 0))*k
            assert b["scan_fields"][1] == (2 + (d > 0))*k
            assert saved == max(0, 2*d - 1)*k
    return old, new


a, b = compare("", 43)
compare("forward-", 7)
compare("paths-", 30)
for key in ("ports", "solves", "snapshots", "checks", "emit_fields", "scan_fields", "reuse", "plan"):
    for side, cases in (("old", a), ("new", b)):
        rows = [case[key] for case in cases.values() if key in case]
        if rows:
            counts, units = zip(*rows)
            print(key, side, sum(x > 0 for x in counts), "files", sum(counts), "events", sum(units), "units")
