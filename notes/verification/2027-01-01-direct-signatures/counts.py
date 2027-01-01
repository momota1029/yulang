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
        count, calls = b["signature"]
        assert a["solves"][0] - b["solves"][0] == count, case
        assert a["checks"][0] - b["checks"][0] == count, case
        assert a["snapshots"] == b["snapshots"], case
        assert a["open"] == b["open"], case
        assert a["substituted"][1] == b["substituted"][1] + calls, case
        assert a["installed"][0] == b["share"][0], case
        if prefix == "forward-":
            depth = int(case.removeprefix("forward"))
            assert (count, calls) == (2, depth), case
            assert a["ports"][0] == 18 and b["ports"][0] == 12, case
        if prefix == "paths-":
            k, depth = map(int, case.removeprefix("route").split("-"))
            # Observed on this grid, independent of the field relay counts.
            ports = 2 * k * depth + 4 * k + 2 * depth + 10
            assert (a["ports"][0], b["ports"][0]) == (ports + 3, ports), case
            edges = 2 * depth + 2
            assert a["field"][0] == k * edges, case
            assert b["share"] == (edges, k * edges), case
            assert b["index"] == (2, 2 * k), case
            assert not b["field"][0] and not b["field_more"][0], case
    return old, new


a, b = compare("", 43)
compare("forward-", 7)
compare("paths-", 30)
for key in ("ports", "solves", "checks", "snapshots", "open", "substituted",
            "body_attempt", "signature", "installed", "forest", "share",
            "collision", "index", "field", "field_more"):
    for side, cases in (("old", a), ("new", b)):
        rows = [case[key] for case in cases.values() if key in case]
        if rows:
            counts, units = zip(*rows)
            print(key, side, sum(x > 0 for x in counts), "files", sum(counts), "events", sum(units), "units")
