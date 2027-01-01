"""Check the work equations per input, independently of elapsed time."""
import csv
from itertools import product
from pathlib import Path
import sys

root = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).parent


def read(name):
    data = {}
    with (root / (name + ".csv")).open() as stream:
        for row in csv.DictReader(stream):
            case = data.setdefault(row["case"], {})
            assert row["stage"] not in case
            case[row["stage"]] = (int(row["events"]), int(row["units"]))
    return data


def check(prefix, cases):
    old, new = read(prefix + "control"), read(prefix + "final")
    assert len(old) == cases and list(old) == list(new)
    for name, a in old.items():
        b = new[name]
        for stage in ("effects", "opened", "compile", "execute"):
            assert a[stage] == b[stage], (name, stage)
        for stage in ("bodies", "solves", "checks"):
            assert a[stage][0] == b[stage][0], (name, stage)
        extra = b["spine"][1]
        assert a["direct"][1] + extra == b["direct"][1], name
        saved = extra + b["projection"][1]
        assert a["ports"][1] - b["ports"][1] == saved, name
    return old, new


old, new = check("", 43)
for stage in ("ports", "checks", "columns", "family", "snapshots", "cycle_slots"):
    print(stage, "changed on", sum(old[k][stage] != new[k][stage] for k in old), "of", len(old))

old, new = check("reuse-", 25)
for n, m in product((2, 4, 8, 16, 32), (1, 2, 4, 16, 64)):
    case = f"sum{n:02}-{m:02}"
    assert new[case]["spine"][1] == (n - 1) * m, case

old, new = check("flat-", 30)
for n, m in product((4, 8, 16, 32, 64, 128), (8, 16, 32, 64, 128)):
    case = f"flat{n:03}-{m:03}"
    assert new[case]["projection"] == (1, n * m), case
    assert old[case]["columns"] == (m, n * m), case
    assert new[case]["columns"] == (2, 2 * n), case
print("all 25 call and 30 projection equations match")
