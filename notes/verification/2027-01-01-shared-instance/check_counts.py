"""Validate work counts on individual files, including the cold opening."""
import csv
from itertools import product
from pathlib import Path
import sys

root = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).parent


def read(file):
    data = {}
    with (root / (file + ".csv")).open() as f:
        for row in csv.DictReader(f):
            rec = data.setdefault(row["case"], {})
            assert row["stage"] not in rec
            rec[row["stage"]] = int(row["units"])
    return data


def check(prefix, size):
    old, new = read(prefix + "control"), read(prefix + "final")
    assert len(old) == size and list(old) == list(new)
    for case, before in old.items():
        after = new[case]
        for stage in ("bodies", "solves", "checks", "ports", "effects", "opened"):
            assert before[stage] == after[stage], (case, stage)
        assert before["intern"] == after["intern"] + after["lookup"], case
    return old, new


old, new = check("", 43)
for stage in ("instance", "selection", "intern", "execute", "compile"):
    changed = sum(old[k][stage] != new[k][stage] for k in old)
    print(stage, "changed on", changed, "of", len(old))

old, new = check("reuse-", 25)
for width, uses in product((2, 4, 8, 16, 32), (1, 2, 4, 16, 64)):
    case = f"sum{width:02}-{uses:02}"
    for stage in ("selection", "candidates"):
        assert old[case][stage] == (width + 1) * uses, case
        assert new[case][stage] == (width + 1) * min(uses, 2), case
    # The first file includes an unrelated library opening in the same driver.
    if case != "sum02-01":
        assert new[case]["execute"] == 2 * width * (uses - 1), case
print("all 25 combinations match")
